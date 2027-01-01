/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import Mathlib.Topology.Algebra.Module.Cardinality
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSELimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeEndpoints
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikePhaseTransition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWignerFourthMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparablePosteriorMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeReplicaPotential
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment

/-!
# The limit of the squared overlap in the spiked Wigner model

The free entropies of the spiked Wigner model are convex in the signal-to-noise ratio `lam`, and
they converge to the supremum over `m` of the replica-symmetric free entropy. The supremum is
convex, so it is differentiable for all but countably many `lam`. Where it is differentiable, the
replica-symmetric free entropy has a unique maximizer `m*`, and the second moment of the overlap
`x · x* / N` under the posterior converges to `m*²`, because the finite-size derivative is
`E ⟨(x · x* / N)²⟩ / 4` up to `O(1 / N)`. The properties of the supremum are in
`SpikeReplicaPotential.lean`.

## Main results

* `ProbabilityTheory.tendsto_quenchedPosterior_sq_overlap_spikeWigner`: the limit of the squared
  overlap where the variational free entropy is differentiable, for a prior with a finite fourth
  moment.
* `ProbabilityTheory.eventually_lt_quenchedPosterior_sq_overlap_spikeWigner`: a lower bound of the
  squared overlap at every `lam`, from a maximizer at a smaller signal-to-noise ratio.
* `ProbabilityTheory.exists_countable_forall_tendsto_sq_overlap_spikeWigner`: for all but countably
  many `lam` with `lam v² > 1` the limit is positive, where `v` is the variance of the prior.
* `ProbabilityTheory.tendsto_quenchedPosterior_sq_overlap_spikeWigner_gaussianReal`: for the
  standard Gaussian prior the limit is `max 0 (1 - 1 / lam) ^ 2`, for every `lam > 0`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapters 8 and 9.
* M. Lelarge and L. Miolane, *Fundamental limits of symmetric low-rank matrix estimation*,
  Probab. Theory Related Fields 173 (2019).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology

namespace ProbabilityTheory

/-- **The sum of `E ⟨x_i x_j⟩²` over the pairs `i ≤ j`**, in terms of the squared overlap and the
diagonal terms. The prior has a finite fourth moment. -/
private theorem two_mul_sum_integral_sq_pairMean {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h4 : Integrable (fun x => x ^ 4) μ)
    (a : SymPairs ι → ℝ) :
    2 * ∑ k : SymPairs ι, ∫ p, separableMean (Measure.pi fun _ : ι => μ) a
        (fun p x => x p.val.1 * x p.val.2) p.1 p.2 k ^ 2
        ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1) =
      quenchedPosterior (Measure.pi fun _ : ι => μ) a (fun p x => x p.val.1 * x p.val.2)
          (fun p x => (∑ i, p.1 i * x i) ^ 2) +
        ∑ i, ∫ p, (∫ x, x i * x i ∂separablePosterior (Measure.pi fun _ : ι => μ) a
          (fun (p : SymPairs ι) x => x p.val.1 * x p.val.2) p.1 p.2) ^ 2
          ∂(Measure.pi fun _ : ι => μ).prod
            (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1) := by
  have h := quenchedPosterior_sum_mul_eq (ν := Measure.pi fun _ : ι => μ)
    (u := fun (p : SymPairs ι) x => x p.val.1 * x p.val.2) Finset.univ
    (g := fun (q : ι × ι) x => x q.1 * x q.2) (fun p => by fun_prop) (fun q => by fun_prop)
    (fun q => memLp_two_mul_pi h4 q.1 q.2) a
  have hsq (p : (ι → ℝ) × (SymPairs ι → ℝ)) (x : ι → ℝ) :
      ∑ q : ι × ι, p.1 q.1 * p.1 q.2 * (x q.1 * x q.2) = (∑ i, p.1 i * x i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp only [hsq] at h
  rw [h, Fintype.sum_prod_type]
  simp only [separableMean_def]
  exact two_mul_sum_symPairs_eq (fun i j => ∫ p, (∫ x, x i * x j ∂separablePosterior
    (Measure.pi fun _ : ι => μ) a (fun (p : SymPairs ι) x => x p.val.1 * x p.val.2) p.1 p.2) ^ 2
    ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1))
    fun i j => by simp only [mul_comm]

/-- The diagonal terms are negligible after division by `N²`. -/
private theorem tendsto_sum_integral_sq_diagMean_div_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x => x ^ 4) μ) (a : (N : ℕ) → SymPairs (Fin (N + 1)) → ℝ) :
    Tendsto (fun N : ℕ => (∑ i, ∫ p, (∫ x, x i * x i
        ∂separablePosterior (Measure.pi fun _ : Fin (N + 1) => μ) (a N)
          (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2) p.1 p.2) ^ 2
        ∂(Measure.pi fun _ : Fin (N + 1) => μ).prod
          (Measure.pi fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)) /
      ((N + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun N : ℕ => (∫ x, x ^ 4 ∂μ) * (1 / ((N : ℝ) + 1)))
    (fun N => div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun p => sq_nonneg _)
      (sq_nonneg _)) (fun N => ?_) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (∫ x, x ^ 4 ∂μ))
  have h (i : Fin (N + 1)) := integral_sq_integral_separablePosterior_le
    (ν := Measure.pi fun _ : Fin (N + 1) => μ)
    (u := fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2) (g := fun x => x i * x i)
    (fun p => by fun_prop) (by fun_prop) (memLp_two_mul_pi h4 i i) (a N)
  have h' (i : Fin (N + 1)) : ∫ x : Fin (N + 1) → ℝ, (x i * x i) ^ 2 ∂Measure.pi (fun _ => μ) =
      ∫ x, x ^ 4 ∂μ := by
    rw [← integral_comp_eval (μ := fun _ : Fin (N + 1) => μ) (i := i) (f := fun x => x ^ 4)
      (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    (h i).trans_eq (h' i)) (sq_nonneg _)).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **The squared overlap of the spiked Wigner model converges to `m₀²`**, where `m₀` maximizes the
replica-symmetric free entropy at a signal-to-noise ratio `lam > 0` at which the maximum is
differentiable in `lam`. The prior `μ` has a finite fourth moment, and `K` is at least its second
moment. By `countable_not_differentiableAt_sSup_spikeRSFreeEntropy` the hypothesis holds for
all but countably many `lam`, and by `differentiableAt_sSup_spikeRSFreeEntropy_iff` it is equivalent
to the uniqueness of `m₀`. The expectation is over the signal, the noise and the posterior. -/
theorem tendsto_quenchedPosterior_sq_overlap_spikeWigner {K lam m₀ : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h4 : Integrable (fun x => x ^ 4) μ) (hK : ∫ x, x ^ 2 ∂μ ≤ K)
    (hlam : 0 < lam)
    (hdiff : DifferentiableAt ℝ (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 K)) lam)
    (hm₀ : m₀ ∈ Icc 0 K) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m₀) :
    Tendsto (fun N : ℕ => quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ)
        (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
        (fun p x => ((∑ i, p.1 i * x i) / (N + 1 : ℕ)) ^ 2)) atTop (𝓝 (m₀ ^ 2)) := by
  have h2 := integrable_sq_of_integrable_pow_four h4
  set a := fun N : ℕ => fun _ : SymPairs (Fin (N + 1)) => √(lam / (N + 1 : ℕ)) with ha
  have h := tendsto_mul_sum_integral_sq_separableMean (l := atTop)
    (ν := fun N => Measure.pi fun _ : Fin (N + 1) => μ)
    (u := fun N (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
    (c := fun N _ => √(1 / (N + 1 : ℕ))) (r := fun N => ((N + 1 : ℕ) : ℝ)⁻¹)
    (fun N p => by fun_prop) (fun N p => memLp_two_mul_pi h4 _ _)
    (fun _ _ => sqrt_nonneg _) (fun _ => by positivity) le_rfl ⟨hlam, lt_add_one lam⟩
    (fun y hy => ?_) hdiff
  · rw [(hasDerivAt_sSup_spikeRSFreeEntropy h2 hK hlam hm₀ hmax fun m hm hm' =>
      ((differentiableAt_sSup_spikeRSFreeEntropy_iff h2 hK hlam).1 hdiff).unique
        ⟨hm, hm'⟩ ⟨hm₀, hmax⟩).deriv] at h
    have key := (h.const_mul 2).sub (tendsto_sum_integral_sq_diagMean_div_sq h4 a)
    have e : 2 * (2 * (m₀ ^ 2 / 4)) - 0 = m₀ ^ 2 := by ring
    rw [e] at key
    refine key.congr fun N => ?_
    have h1 := two_mul_sum_integral_sq_pairMean h4 (a N)
    simp only [← sqrt_mul hlam.le, mul_one_div, ← Finset.mul_sum,
      sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (N + 1 : ℕ))]
    simp only [quenchedPosterior_def, div_pow, integral_div, ha] at h1 ⊢
    rw [eq_sub_of_add_eq h1.symm]
    ring
  · refine (tendsto_integral_log_spikeWignerZ h4 hK hy.1.le).congr fun N => ?_
    rw [← separableFreeEntropy_pairs_eq, Fintype.card_fin, div_eq_inv_mul]
    simp only [← sqrt_mul hy.1.le, mul_one_div]

/-- **A lower bound of the squared overlap at every signal-to-noise ratio.** Let `m ≥ 0` maximize
the replica-symmetric free entropy at some `lam' ∈ (0, lam)`. Then for every `c < m²` the second
moment of the overlap at `lam` is eventually larger than `c`. The supremum need not be
differentiable at `lam` or at `lam'`. -/
theorem eventually_lt_quenchedPosterior_sq_overlap_spikeWigner {lam lam' m c : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h4 : Integrable (fun x => x ^ 4) μ) (hlam' : 0 < lam')
    (h : lam' < lam) (hm : 0 ≤ m) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam') (Ici 0) m)
    (hc : c < m ^ 2) :
    ∀ᶠ N : ℕ in atTop, c < quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ)
      (fun _ => √(lam / (N + 1 : ℕ))) (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
      (fun p x => ((∑ i, p.1 i * x i) / (N + 1 : ℕ)) ^ 2) := by
  have h2 := integrable_sq_of_integrable_pow_four h4
  -- a signal-to-noise ratio between `lam'` and `lam` at which the limit is known
  obtain ⟨y, hy, hy₁, hy₂⟩ := ((countable_not_differentiableAt_sSup_spikeRSFreeEntropy h2
    (integral_nonneg (μ := μ) fun x => sq_nonneg x)).dense_compl ℝ).exists_between h
  have hy0 := hlam'.trans hy₁
  have hdiff := not_not.1 fun hd => hy ⟨hy0, hd⟩
  obtain ⟨m', ⟨hm', hmax'⟩, -⟩ := (differentiableAt_sSup_spikeRSFreeEntropy_iff h2 le_rfl hy0).1
    hdiff
  have hle := le_of_isMaxOn_spikeRSFreeEntropy_of_lt h2 hlam' hy₁ hm hmax hm'.1
    ((isMaxOn_Ici_spikeRSFreeEntropy_iff h2 le_rfl hy0).2 ⟨hm', hmax'⟩).2
  have key := (tendsto_quenchedPosterior_sq_overlap_spikeWigner h4 le_rfl hy0 hdiff hm' hmax').sub
    (tendsto_sum_integral_sq_diagMean_div_sq h4 fun N _ => √(lam / (N + 1 : ℕ)))
  rw [sub_zero] at key
  refine (key.eventually_const_lt (hc.trans_le (pow_le_pow_left₀ hm hle 2))).mono fun N hN =>
    hN.trans_le (sub_le_iff_le_add.2 ?_)
  have hmono := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    fun (k : SymPairs (Fin (N + 1))) _ => integral_sq_separableMean_mono
      (ν := Measure.pi fun _ : Fin (N + 1) => μ)
      (u := fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2) (fun p => by fun_prop)
      (a := fun _ => √(y / (N + 1 : ℕ))) (c := fun _ => √(lam / (N + 1 : ℕ)))
      (fun _ => (abs_of_nonneg (sqrt_nonneg _)).trans_le (by gcongr)) (by fun_prop)
      (memLp_two_mul_pi h4 k.val.1 k.val.2)) (zero_le_two (α := ℝ))
  have e₁ := two_mul_sum_integral_sq_pairMean h4 fun _ : SymPairs (Fin (N + 1)) =>
    √(y / (N + 1 : ℕ))
  have e₂ := two_mul_sum_integral_sq_pairMean h4 fun _ : SymPairs (Fin (N + 1)) =>
    √(lam / (N + 1 : ℕ))
  simp only [separableMean_def] at e₁ e₂
  rw [e₁, e₂] at hmono
  have hd := (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun p => sq_nonneg _)).trans hmono
  simp only [quenchedPosterior_def, div_pow, integral_div] at hd ⊢
  rw [← add_div]
  exact div_le_div_of_nonneg_right hd (sq_nonneg _)

/-- **A positive limit of the squared overlap above the spectral threshold.** Let the prior have the
variance `v` and a finite fourth moment. There is a countable set of signal-to-noise ratios such
that, for all other `lam > 0` with `lam v² > 1`, the second moment of the overlap converges to the
square of a positive number, the unique maximizer of the replica-symmetric free entropy. -/
theorem exists_countable_forall_tendsto_sq_overlap_spikeWigner {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h4 : Integrable (fun x => x ^ 4) μ) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ lam > 0, 1 < lam * Var[fun x => x; μ] ^ 2 → lam ∉ S → ∃ m₀ > 0,
      Tendsto (fun N : ℕ => quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ)
        (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
        (fun p x => ((∑ i, p.1 i * x i) / (N + 1 : ℕ)) ^ 2)) atTop (𝓝 (m₀ ^ 2)) := by
  have h2 := integrable_sq_of_integrable_pow_four h4
  refine ⟨_, countable_not_differentiableAt_sSup_spikeRSFreeEntropy h2
    (integral_nonneg (μ := μ) fun x => sq_nonneg x), fun lam hlam hv hS => ?_⟩
  have hdiff := not_not.1 fun h => hS ⟨hlam, h⟩
  obtain ⟨m₀, ⟨hm₀, hmax⟩, -⟩ :=
    (differentiableAt_sSup_spikeRSFreeEntropy_iff h2 le_rfl hlam).1 hdiff
  exact ⟨m₀, pos_of_isMaxOn_spikeRSFreeEntropy_of_one_lt h2 le_rfl hlam hv hm₀ hmax,
    tendsto_quenchedPosterior_sq_overlap_spikeWigner h4 le_rfl hlam hdiff hm₀ hmax⟩

/-- **A positive limit of the squared overlap for signs `±1` with equal probability**, for all
`lam > 1` outside a countable set. -/
theorem exists_countable_forall_tendsto_sq_overlap_rademacher :
    ∃ S : Set ℝ, S.Countable ∧ ∀ lam > 1, lam ∉ S → ∃ m₀ > 0,
      Tendsto (fun N : ℕ => quenchedPosterior
        (Measure.pi fun _ : Fin (N + 1) => TauCeti.Probability.rademacherMeasure)
        (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
        (fun p x => ((∑ i, p.1 i * x i) / (N + 1 : ℕ)) ^ 2)) atTop (𝓝 (m₀ ^ 2)) := by
  obtain ⟨S, hS, h⟩ := exists_countable_forall_tendsto_sq_overlap_spikeWigner
    (TauCeti.integrable_pow_of_ae_abs_le TauCeti.Probability.ae_abs_le_one_rademacherMeasure 4)
  refine ⟨S, hS, fun lam hlam => h lam (one_pos.trans hlam) ?_⟩
  rw [show Var[fun x : ℝ => x; TauCeti.Probability.rademacherMeasure] = 1 from
    TauCeti.Probability.variance_id_rademacherMeasure]
  linarith only [hlam]

/-- **The squared overlap for the standard Gaussian prior** converges to `max 0 (1 - 1 / lam) ^ 2`
at every signal-to-noise ratio `lam > 0`. The maximizer is explicit and unique, so there is no
exceptional set. -/
theorem tendsto_quenchedPosterior_sq_overlap_spikeWigner_gaussianReal {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
        (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
        (fun p x => ((∑ i, p.1 i * x i) / (N + 1 : ℕ)) ^ 2)) atTop
      (𝓝 (max 0 (1 - 1 / lam) ^ 2)) := by
  have h4 := TauCeti.integrable_pow_gaussianReal 0 1 4
  have h2 := integrable_sq_of_integrable_pow_four h4
  have hK := integral_sq_gaussianReal_zero_one.le
  obtain ⟨m, hm, hmax⟩ := exists_isMaxOn_spikeRSFreeEntropy h2 zero_le_one hlam.le
  rw [← eq_max_of_isMaxOn_spikeRSFreeEntropy_gaussianReal hlam hm hmax]
  refine tendsto_quenchedPosterior_sq_overlap_spikeWigner h4 hK hlam
    ((differentiableAt_sSup_spikeRSFreeEntropy_iff h2 hK hlam).2
      ⟨m, ⟨hm, hmax⟩, fun m' h => ?_⟩) hm hmax
  rw [eq_max_of_isMaxOn_spikeRSFreeEntropy_gaussianReal hlam h.1 h.2,
    ← eq_max_of_isMaxOn_spikeRSFreeEntropy_gaussianReal hlam hm hmax]

end ProbabilityTheory
