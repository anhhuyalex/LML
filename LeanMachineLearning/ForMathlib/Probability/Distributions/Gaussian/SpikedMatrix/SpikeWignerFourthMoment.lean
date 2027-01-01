/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.PriorComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeEndpoints
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikePhaseTransition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeReplicaPotential
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The spiked Wigner model with a prior of finite fourth moment

The replica-symmetric formula for the free entropy of the spiked Wigner model is proved in
`SpikePhaseTransition.lean` for a prior with bounded support. Here the prior has a finite fourth
moment. The observations include the diagonal entries `x_i²`, whose signal has a second moment only
if the prior has a fourth moment.

The proof replaces the prior by its image under the truncation to `[-L, L]`. By the comparison of
two priors (`abs_separableFreeEntropy_sub_le`) the free entropy per site changes by a quantity
which does not depend on the size `N` and tends to zero as `L → ∞`. The bound for an entry
`x_i x_j` uses only the Cauchy--Schwarz inequality, so the diagonal entries need no separate
argument. The supremum of the replica-symmetric potential changes little too.

## Main results

* `ProbabilityTheory.memLp_two_mul_pi`: the entries of the signal are square-integrable.
* `ProbabilityTheory.tendsto_integral_log_spikeWignerZ`: the limit of the free entropy per site is
  the supremum of the replica-symmetric potential over `[0, K]`, for every `K ≥ 𝔼 X²`.
* `ProbabilityTheory.tendsto_integral_log_spikeWignerZ_Ici`: the same with the supremum over all
  `m ≥ 0`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Section 8.4.
* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473, for the reduction to priors with bounded support.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam K : ℝ} {g : ℝ → ℝ}

section Comparison

variable {ι : Type*} [Fintype ι]

/-- The second moment of a product of functions of two coordinates, which may coincide. -/
private theorem integrable_and_integral_sq_mul_le {f h : ℝ → ℝ} (hf : Measurable f)
    (hh : Measurable h) (hf4 : Integrable (fun x => f x ^ 4) μ)
    (hh4 : Integrable (fun x => h x ^ 4) μ) (i j : ι) :
    Integrable (fun x : ι → ℝ => (f (x i) * h (x j)) ^ 2) (Measure.pi fun _ => μ) ∧
      ∫ x : ι → ℝ, (f (x i) * h (x j)) ^ 2 ∂Measure.pi (fun _ => μ) ≤
        √((∫ x, f x ^ 4 ∂μ) * ∫ x, h x ^ 4 ∂μ) := by
  have hL {f : ℝ → ℝ} (hf : Measurable f) (hf4 : Integrable (fun x => f x ^ 4) μ) (i : ι) :
      MemLp (fun x : ι → ℝ => f (x i) ^ 2) 2 (Measure.pi fun _ => μ) ∧
        ∫ x : ι → ℝ, (f (x i) ^ 2) ^ 2 ∂Measure.pi (fun _ => μ) = ∫ x, f x ^ 4 ∂μ := by
    have he := measurePreserving_eval (fun _ : ι => μ) i
    have hm : AEStronglyMeasurable (fun x : ι → ℝ => f (x i) ^ 2) (Measure.pi fun _ => μ) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    simp only [memLp_two_iff_integrable_sq hm, ← pow_mul, Nat.reduceMul]
    exact ⟨he.integrable_comp_of_integrable hf4,
      integral_comp_eval (μ := fun _ : ι => μ) (f := fun x => f x ^ 4) (by fun_prop)⟩
  obtain ⟨hF, hF'⟩ := hL hf hf4 i
  obtain ⟨hH, hH'⟩ := hL hh hh4 j
  simp only [mul_pow]
  refine ⟨hF.integrable_mul hH, (le_abs_self _).trans (abs_le_sqrt ?_)⟩
  rw [← hF', ← hH']
  exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hF hH

/-- The product of two coordinates, which may coincide, is square-integrable if the law of a
coordinate has a fourth moment. -/
theorem memLp_two_mul_pi (h4 : Integrable (fun x => x ^ 4) μ) (i j : ι) :
    MemLp (fun x : ι → ℝ => x i * x j) 2 (Measure.pi fun _ => μ) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2
    (integrable_and_integral_sq_mul_le measurable_id measurable_id h4 h4 i j).1

/-- The mean squared error of an entry of the signal under a contraction of the prior. -/
private theorem integral_sq_mul_sub_mul_le (hg : Measurable g) (hgx : ∀ x, |g x| ≤ |x|)
    (h4 : Integrable (fun x => x ^ 4) μ) (i j : ι) :
    ∫ x : ι → ℝ, (x i * x j - g (x i) * g (x j)) ^ 2 ∂Measure.pi (fun _ => μ) ≤
      4 * √((∫ x, (x - g x) ^ 4 ∂μ) * ∫ x, x ^ 4 ∂μ) := by
  have hd : Integrable (fun x => (x - g x) ^ 4) μ := by
    refine (h4.const_mul 16).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have h := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub x (g x)).trans (add_le_add_right (hgx x) |x|)) 4
    rw [← two_mul, mul_pow, Even.pow_abs (⟨2, rfl⟩ : Even 4), Even.pow_abs (⟨2, rfl⟩ : Even 4)] at h
    rw [norm_of_nonneg (by positivity)]
    linarith only [h]
  have h1 := integrable_and_integral_sq_mul_le (f := fun x => x - g x) (h := id) (by fun_prop)
    measurable_id hd h4 i j
  have h2 := integrable_and_integral_sq_mul_le (f := fun x => x - g x) (h := id) (by fun_prop)
    measurable_id hd h4 j i
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((h1.1.const_mul 2).add (h2.1.const_mul 2)) (ae_of_all _ fun x => ?_)).trans ?_
  · have h := mul_le_mul_of_nonneg_right (sq_le_sq.2 (hgx (x i))) (sq_nonneg (x j - g (x j)))
    have h' := sq_nonneg ((x i - g (x i)) * x j - g (x i) * (x j - g (x j)))
    dsimp only [Pi.add_apply, id_eq]
    linarith only [h, h']
  · refine (integral_add (h1.1.const_mul 2) (h2.1.const_mul 2)).trans_le ?_
    rw [integral_const_mul, integral_const_mul]
    simp only [id_eq] at h1 h2 ⊢
    linarith only [h1.2, h2.2]

/-- **A contraction of the prior changes the free entropy per site little**, for every number of
sites. -/
private theorem abs_integral_log_spikeWignerZ_sub_map_le [LinearOrder ι] [Nonempty ι]
    (hg : Measurable g) (hgx : ∀ x, |g x| ≤ |x|) (h4 : Integrable (fun x => x ^ 4) μ)
    (hlam : 0 ≤ lam) :
    |(∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ) ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1)
        ∂Measure.pi (fun _ : ι => μ)) / Fintype.card ι -
      (∫ x₀, ∫ ξ, log (spikeWignerZ (μ.map g) lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1)
        ∂Measure.pi (fun _ : ι => μ.map g)) / Fintype.card ι| ≤
      lam * (√(∫ x, x ^ 4 ∂μ) * √(4 * √((∫ x, (x - g x) ^ 4 ∂μ) * ∫ x, x ^ 4 ∂μ))) := by
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hT := measurePreserving_pi (fun _ : ι => μ) (fun _ => μ.map g) fun _ =>
    hg.measurePreserving μ
  have hb (p : SymPairs ι) (x : ι → ℝ) :
      |g (x p.val.1) * g (x p.val.2)| ≤ |x p.val.1 * x p.val.2| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hgx _) (hgx _) (abs_nonneg _) (abs_nonneg _)
  have hL (p : SymPairs ι) := memLp_two_mul_pi (ι := ι) h4 p.val.1 p.val.2
  have hL' (p : SymPairs ι) :
      MemLp (fun x : ι → ℝ => g (x p.val.1) * g (x p.val.2)) 2 (Measure.pi fun _ => μ) :=
    (hL p).mono (by fun_prop) (ae_of_all _ (hb p))
  have hm (p : SymPairs ι) :
      ∫ x : ι → ℝ, (x p.val.1 * x p.val.2) ^ 2 ∂Measure.pi (fun _ => μ) ≤ ∫ x, x ^ 4 ∂μ := by
    have h := (integrable_and_integral_sq_mul_le measurable_id measurable_id h4 h4
      p.val.1 p.val.2).2
    simpa only [id_eq, sqrt_mul_self (integral_nonneg fun x : ℝ => by positivity :
      0 ≤ ∫ x, x ^ 4 ∂μ)] using h
  -- a sum over the pairs of terms at most `a` is at most `lam * N * a`
  have hsum (f : SymPairs ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ p, f p ≤ a) :
      ∑ p, √(lam / Fintype.card ι) ^ 2 * f p ≤ lam * Fintype.card ι * a := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun p _ =>
      mul_le_mul_of_nonneg_left (hf p) (sq_nonneg _)).trans ?_
    rw [sq_sqrt (by positivity), Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card_symPairs_le_sq (by positivity)).trans_eq ?_
    field_simp
  have h0 : 0 ≤ ∫ x, x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  have hM := hsum (fun p => ∫ x : ι → ℝ, (x p.val.1 * x p.val.2) ^ 2 ∂Measure.pi fun _ => μ) h0 hm
  have hM' := hsum (fun p => ∫ x : ι → ℝ, (g (x p.val.1) * g (x p.val.2)) ^ 2
    ∂Measure.pi fun _ => μ) h0 fun p => (integral_mono (hL' p).integrable_sq (hL p).integrable_sq
      fun x => sq_le_sq.2 (hb p x)).trans (hm p)
  have hD := hsum (fun p => ∫ x : ι → ℝ,
    (x p.val.1 * x p.val.2 - g (x p.val.1) * g (x p.val.2)) ^ 2 ∂Measure.pi fun _ => μ)
    (by positivity) fun p => integral_sq_mul_sub_mul_le hg hgx h4 _ _
  beta_reduce at hM hM' hD
  have h := abs_separableFreeEntropy_sub_le (ν := Measure.pi fun _ : ι => μ)
    (u := fun (p : SymPairs ι) x => x p.val.1 * x p.val.2)
    (u' := fun (p : SymPairs ι) x => g (x p.val.1) * g (x p.val.2))
    (fun p => by fun_prop) (fun p => by fun_prop) hL hL'
    (fun _ => √(lam / Fintype.card ι)) hM hM' hD
  rw [separableFreeEntropy_comp_of_measurePreserving hT
    (u := fun (p : SymPairs ι) x => x p.val.1 * x p.val.2) (fun p => by fun_prop),
    separableFreeEntropy_pairs_eq, separableFreeEntropy_pairs_eq] at h
  rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine h.trans_eq ?_
  have hn : 0 ≤ lam * Fintype.card ι := by positivity
  rw [sqrt_mul hn, sqrt_mul hn, mul_mul_mul_comm, mul_self_sqrt hn]
  ring

end Comparison

/-- **A contraction of the prior changes the supremum of the replica-symmetric potential
little.** -/
private theorem abs_sSup_spikeRSFreeEntropy_sub_map_le (hg : Measurable g)
    (hgx : ∀ x, |g x| ≤ |x|) (h2 : Integrable (fun x => x ^ 2) μ) (hK : ∫ x, x ^ 2 ∂μ ≤ K)
    (hlam : 0 ≤ lam) :
    |sSup (spikeRSFreeEntropy μ lam '' Icc 0 K) -
      sSup (spikeRSFreeEntropy (μ.map g) lam '' Icc 0 K)| ≤
      lam * K * (√(∫ x, x ^ 2 ∂μ) * √(∫ x, (x - g x) ^ 2 ∂μ)) := by
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hid : MemLp id 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2
  have hL : MemLp g 2 μ := hid.mono hg.aestronglyMeasurable (ae_of_all _ hgx)
  have : Nonempty (Icc 0 K) := ⟨0, le_rfl, (integral_nonneg fun x => sq_nonneg x).trans hK⟩
  rw [sSup_image', sSup_image']
  refine abs_iSup_sub_iSup_le fun m => ?_
  have h := abs_scalarChannelFreeEntropy_map_sub_le (ν := μ) measurable_id hg hid hL
    (mul_nonneg hlam m.property.1) le_rfl
    (integral_mono hL.integrable_sq h2 fun x => sq_le_sq.2 (hgx x)) le_rfl
  simp only [Measure.map_id, id_eq] at h
  rw [spikeRSFreeEntropy_def, spikeRSFreeEntropy_def, sub_sub_sub_cancel_right]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m.property.2 hlam)
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

/-- **Limit theorem for the free entropy of the spiked Wigner model** (Krzakala--Zdeborová,
Section 8.4), for a prior with a finite fourth moment. For `lam ≥ 0` and every `K ≥ 𝔼 X²`, the free
entropy per site tends to the supremum over `m ∈ [0, K]` of `Φ_den(lam m) - lam m² / 4`. -/
theorem tendsto_integral_log_spikeWignerZ (h4 : Integrable (fun x => x ^ 4) μ)
    (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 ≤ lam) :
    Tendsto (fun N : ℕ =>
      (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (sSup (spikeRSFreeEntropy μ lam '' Icc 0 K))) := by
  have h2 := integrable_sq_of_integrable_pow_four h4
  have t2 := tendsto_integral_sq_sub_truncation h2
  have t4 : Tendsto (fun L : ℝ => ∫ t, (t - max (-L) (min L t)) ^ 4 ∂μ) atTop (𝓝 0) := by
    simpa only [Even.pow_abs (⟨2, rfl⟩ : Even 4)] using
      tendsto_integral_abs_sub_truncation_pow four_ne_zero
        (by simpa only [Even.pow_abs (⟨2, rfl⟩ : Even 4)] using h4)
  have herr := ((((t4.mul_const (∫ x, x ^ 4 ∂μ)).sqrt.const_mul 4).sqrt.const_mul
    (√(∫ x, x ^ 4 ∂μ))).const_mul lam).add
      ((t2.sqrt.const_mul (√(∫ x, x ^ 2 ∂μ))).const_mul (lam * K))
  simp only [zero_mul, mul_zero, add_zero, sqrt_zero] at herr
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨L, hL0, hL⟩ := ((eventually_ge_atTop 0).and
    (herr.eventually_lt_const (half_pos hε))).exists
  have hg : Measurable fun x : ℝ => max (-L) (min L x) := by fun_prop
  have hgx (x : ℝ) : |max (-L) (min L x)| ≤ |x| := TauCeti.abs_max_min_le_abs hL0 x
  have : IsProbabilityMeasure (μ.map fun x => max (-L) (min L x)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hb : ∀ᵐ x ∂μ.map (fun x => max (-L) (min L x)), |x| ≤ L :=
    (ae_map_iff hg.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).2
      (ae_of_all _ fun x => abs_max_neg_min_left_le hL0 x)
  have hI := TauCeti.integrable_pow_of_ae_abs_le hb 2
  have hKL : ∫ x, x ^ 2 ∂μ.map (fun x => max (-L) (min L x)) ≤ K := by
    rw [integral_map hg.aemeasurable (by fun_prop)]
    exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) h2
      (ae_of_all _ fun x => sq_le_sq.2 (hgx x))).trans hK
  have hlim := tendsto_integral_log_spikeWignerZ_of_ae_abs_le hb hlam
  rw [← sSup_spikeRSFreeEntropy_Ici_eq hI (integral_sq_le_sq_of_ae_abs_le hb) hlam,
    sSup_spikeRSFreeEntropy_Ici_eq hI hKL hlam] at hlim
  filter_upwards [Metric.tendsto_nhds.1 hlim _ (half_pos hε)] with N hN
  have h1 := abs_integral_log_spikeWignerZ_sub_map_le (ι := Fin (N + 1)) hg hgx h4 hlam
  have h3 := abs_sSup_spikeRSFreeEntropy_sub_map_le hg hgx h2 hK hlam
  rw [Fintype.card_fin] at h1
  rw [Real.dist_eq] at hN ⊢
  have h1 := abs_le.1 h1
  have h3 := abs_le.1 h3
  have hN := abs_lt.1 hN
  exact abs_lt.2 ⟨by linarith only [h1.1, h3.2, hN.1, hL], by linarith only [h1.2, h3.1, hN.2, hL]⟩

/-- **Limit theorem for the free entropy of the spiked Wigner model, with the supremum over all
`m ≥ 0`**, as in the source, for a prior with a finite fourth moment. -/
theorem tendsto_integral_log_spikeWignerZ_Ici (h4 : Integrable (fun x => x ^ 4) μ)
    (hlam : 0 ≤ lam) :
    Tendsto (fun N : ℕ =>
      (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (sSup (spikeRSFreeEntropy μ lam '' Ici 0))) := by
  rw [sSup_spikeRSFreeEntropy_Ici_eq (integrable_sq_of_integrable_pow_four h4) le_rfl hlam]
  exact tendsto_integral_log_spikeWignerZ h4 le_rfl hlam

end ProbabilityTheory
