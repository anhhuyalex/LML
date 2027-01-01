/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Function.L1Space.Integrable
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.SumSq
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInMeasureCalculus
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPStateEvolution
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AmpDenoiser
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPRecursion
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeReplicaPotential

/-!
# State evolution of Bayes-optimal approximate message passing

With the posterior-mean denoisers of the scalar Gaussian channel, the state evolution of the
message passing iteration is the recursion `m ↦ q (lam m)` for the overlap.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampField_denoiser`: the empirical averages of the
  Bayes-optimal iteration.
* `ProbabilityTheory.tendsto_measureReal_ampField_matrix_sq_error`: the error of the estimator of
  the rank-one matrix tends to `ρ² - q²`.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (9.43)-(9.45) and
  (12.107)-(12.109).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R lam : ℝ}

/-- The Bayes-optimal denoiser of the step `k`: the posterior mean of the scalar channel at
signal-to-noise ratio `lam m k`, where `m (k+1) = q (lam m k)` and `m 0 = 0`. The first step
ignores its argument. -/
def ampBayesDenoiser (μ : Measure ℝ) (lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  η[μ, (lam * (fun m => scalarChannelOverlap μ (lam * m))^[k] 0),
    (if k = 0 then 0 else √lam * x)]

/-- Unfolding lemma for `ampBayesDenoiser`. -/
theorem ampBayesDenoiser_def (μ : Measure ℝ) (lam : ℝ) (k : ℕ) (x : ℝ) :
    ampBayesDenoiser μ lam k x =
      η[μ, (lam * (fun m => scalarChannelOverlap μ (lam * m))^[k] 0),
        (if k = 0 then 0 else √lam * x)] := (rfl)

/-- The overlaps of state evolution stay in `[0, R²]`. -/
private theorem iterate_overlap_mem (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ) :
    (fun m => scalarChannelOverlap μ (lam * m))^[k] 0 ∈ Icc 0 (R ^ 2) := by
  have h : MapsTo (fun m => scalarChannelOverlap μ (lam * m)) (Icc 0 (R ^ 2)) (Icc 0 (R ^ 2)) :=
    fun _ hm => scalarChannelOverlap_mem_Icc (TauCeti.integrable_pow_of_ae_abs_le hμ 2)
      (integral_sq_le_sq_of_ae_abs_le hμ) (mul_nonneg hlam hm.1)
  exact h.iterate k ⟨le_rfl, sq_nonneg R⟩

/-- The derivative of the Bayes-optimal denoiser, and its bound. -/
private theorem hasDerivAt_ampBayesDenoiser (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (j : ℕ) (x : ℝ) :
    HasDerivAt (ampBayesDenoiser μ lam j)
      ((if j = 0 then 0 else √lam) * variance id (μ.tilted fun a =>
        (if j = 0 then 0 else √lam * x) * a -
          lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0 * a ^ 2 / 2)) x := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [↓reduceIte, zero_mul]
    exact hasDerivAt_const x (η[μ, (lam * 0), 0])
  have h := (hasDerivAt_denoiser_right hμ
    (lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0) (√lam * x)).comp x
    ((hasDerivAt_id x).const_mul √lam)
  simp only [ite_eq_right hj]
  refine (h.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv (by ring)
  simp [ampBayesDenoiser_def, hj]

private theorem abs_deriv_ampBayesDenoiser_le (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (j : ℕ) (x : ℝ) :
    |(if j = 0 then 0 else √lam) * variance id (μ.tilted fun a =>
        (if j = 0 then 0 else √lam * x) * a -
          lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0 * a ^ 2 / 2)| ≤
      √lam * R ^ 2 := by
  have hc : 0 ≤ (if j = 0 then 0 else √lam) ∧ (if j = 0 then 0 else √lam) ≤ √lam := by
    split_ifs
    exacts [⟨le_rfl, Real.sqrt_nonneg _⟩, ⟨Real.sqrt_nonneg _, le_rfl⟩]
  have hvar := variance_denoiser_mem_Icc hμ
    (lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0)
    (if j = 0 then 0 else √lam * x)
  rw [abs_mul, abs_of_nonneg hc.1, abs_of_nonneg hvar.1]
  exact mul_le_mul hc.2 hvar.2 hvar.1 (Real.sqrt_nonneg _)

/-- The Bayes-optimal denoisers are Lipschitz. -/
private theorem lipschitzWith_ampBayesDenoiser (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (j : ℕ) :
    LipschitzWith (Real.toNNReal (√lam * R ^ 2)) (ampBayesDenoiser μ lam j) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x => (hasDerivAt_ampBayesDenoiser hμ j x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_ampBayesDenoiser hμ j x).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
  exact abs_deriv_ampBayesDenoiser_le hμ j x

omit [IsProbabilityMeasure μ] in
/-- On the state evolution field `√lam m V + √m Z`, the denoiser of step `k + 1` is the posterior
mean of the scalar channel at signal-to-noise ratio `lam m`, where `m = m (k+1)`. -/
private theorem ampBayesDenoiser_succ_apply (hlam : 0 ≤ lam) {k : ℕ}
    (hm0 : 0 ≤ (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0) (p : ℝ × ℝ) :
    let m := (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0
    ampBayesDenoiser μ lam (k + 1) (√lam * m * p.1 + √m * p.2) =
      postMean[μ, (lam * m), (√(lam * m) * p.1 + p.2)] := by
  intro m
  have harg : √lam * (√lam * m * p.1 + √m * p.2) = √(lam * m) * (√(lam * m) * p.1 + p.2) := by
    rw [mul_add (√(lam * m)), ← mul_assoc (√(lam * m)),
      Real.mul_self_sqrt (mul_nonneg hlam hm0), Real.sqrt_mul hlam]
    linear_combination m * p.1 * Real.mul_self_sqrt hlam
  rw [ampBayesDenoiser_def, ite_eq_right k.succ_ne_zero, harg, denoiser_sqrt_mul_eq_postMean]

/-- With the Bayes-optimal denoisers, state evolution is `(μ, τ) = (√lam m, √m)`. -/
theorem ampStateEvolution_ampBayesDenoiser (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ) :
    ampStateEvolution μ id lam (fun j _ => ampBayesDenoiser μ lam j) (k + 1) =
      (√lam * (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0,
        √((fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0)) := by
  induction k with
  | zero =>
    have h0 (y : ℝ) : postMean[μ, 0, y] = η[μ, 0, 0] := by
      rw [← denoiser_sqrt_mul_eq_postMean, Real.sqrt_zero, zero_mul]
    have hη : η[μ, 0, 0] = ∫ x, x ∂μ := by simp
    have hq : scalarChannelOverlap μ 0 = (∫ x, x ∂μ) ^ 2 := by
      simp only [scalarChannelOverlap_def, h0, hη]
      simp
    have hf (x : ℝ) : ampBayesDenoiser μ lam 0 x = ∫ x, x ∂μ := by
      simp only [ampBayesDenoiser_def, Function.iterate_zero, id_eq, mul_zero, ↓reduceIte, hη]
    rw [ampStateEvolutionAt_succ, Fin.val_last, zero_add, Function.iterate_one, mul_zero, hq]
    simp [hf, integral_fun_fst (fun x : ℝ => x), integral_mul_const, sq]
  | succ k ih =>
    set m := (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0 with hm
    have hm0 : 0 ≤ m := (iterate_overlap_mem hμ hlam (k + 1)).1
    set s := lam * m with hs
    have hs0 : 0 ≤ s := mul_nonneg hlam hm0
    have hnext : (fun m => scalarChannelOverlap μ (lam * m))^[k + 1 + 1] 0 =
        scalarChannelOverlap μ s := Function.iterate_succ_apply' _ _ _
    have hf (p : ℝ × ℝ) : ampBayesDenoiser μ lam (k + 1) (√lam * m * p.1 + √m * p.2) =
        postMean[μ, s, (√s * p.1 + p.2)] := ampBayesDenoiser_succ_apply hlam hm0 p
    rw [ampStateEvolutionAt_succ, Fin.val_last, ih, hnext]
    simp only [id_eq, hf]
    rw [integral_mul_scalarChannelPosteriorMean_eq_overlap
      (TauCeti.integrable_pow_of_ae_abs_le hμ 2) hs0,
      ← scalarChannelOverlap_def]

/-- **State evolution of Bayes-optimal approximate message passing** (Zdeborová, (9.45)): the
empirical average of a test function of the iterate `k + 1` and the signal converges in
probability to its expectation under `√lam m V + √m Z`, where `m = m (k+1)` follows
`m (k+1) = q (lam m k)`. -/
theorem tendsto_measureReal_ampField_denoiser (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    let m := (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0
    let f' := fun j x => (if j = 0 then 0 else √lam) * variance id (μ.tilted fun a =>
      (if j = 0 then 0 else √lam * x) * a -
        lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0 * a ^ 2 / 2)
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => μ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))).real
          {p | ε ≤ |(n : ℝ)⁻¹ * ∑ i, ψ (ampField lam
              (fun j _ => ampBayesDenoiser μ lam j) (fun j _ => f' j) (goeAction p.2)
              (WithLp.toLp 2 p.1) (k + 1) i, p.1 i) -
            ∫ q, ψ (√lam * m * q.1 + √m * q.2, q.1) ∂μ.prod (gaussianReal 0 1)|})
      atTop (𝓝 0) := by
  intro m f'
  have hR : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hμ.exists
    exact (abs_nonneg x).trans hx
  have hf (j : ℕ) (x : ℝ) : HasDerivAt (ampBayesDenoiser μ lam j) (f' j x) x :=
    hasDerivAt_ampBayesDenoiser hμ j x
  have hL (j : ℕ) (x : ℝ) : |f' j x| ≤ √lam * R ^ 2 := abs_deriv_ampBayesDenoiser_le hμ j x
  have hM (j : ℕ) : LipschitzWith (Real.toNNReal (lam * R ^ 3)) (f' j) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [f', ↓reduceIte, zero_mul, sub_self, abs_zero]
      positivity
    simp only [f', ite_eq_right hj, ← mul_sub]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (abs_variance_denoiser_sub_le hμ _ (√lam * y) (√lam * x))
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← mul_sub √lam, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linear_combination R ^ 3 * |x - y| * Real.mul_self_sqrt hlam
  have hfm (j : ℕ) : Measurable fun p : ℝ × ℝ => ampBayesDenoiser μ lam j p.1 :=
    (lipschitzWith_ampBayesDenoiser hμ j).continuous.measurable.comp measurable_fst
  have hp : IsAmpParameters lam (fun _ => lam) (fun j (_ : ℝ) => ampBayesDenoiser μ lam j)
      (fun j _ => f' j) (fun _ j _ => ampBayesDenoiser μ lam j) (fun _ j _ => f' j)
      (fun _ => ⟨R, hR⟩) (fun _ => ⟨√lam * R ^ 2, by positivity⟩)
      (fun _ => Real.toNNReal (lam * R ^ 3)) :=
    .const hfm (fun j _ x => abs_denoiser_le hμ _ _) (fun j _ => hf j) (fun j _ => hL j)
      fun j _ => hM j
  have hcard (n : ℕ) : Fintype.card {_i : Fin n // () = ()} = n :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans (Fintype.card_fin n)
  have h := tendsto_measureReal_ampField_goeAction (ν := fun _ : Unit => μ) (σ := id)
    (b := fun n (_ : Fin n) => ()) (c := fun _ => 1) (R := R) measurable_id (fun _ => hμ)
    (fun _ => tendsto_id.congr fun n => (hcard n).symm)
    (fun _ => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hcard, Fintype.card_fin, NNReal.coe_one, div_self (Nat.cast_ne_zero.2 hn.ne')]))
    hp (k + 1) hψm hψC hψL hε
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, Fintype.card_fin, id_eq,
    ampStateEvolution_ampBayesDenoiser hμ hlam] at h
  exact h

/-- The test functions of the matrix error: with `η` the denoiser of step `k + 1`, the limits of the
empirical averages of `η (xᵢ)²`, `η (xᵢ) x*ᵢ` and `x*ᵢ²`. -/
private theorem tendsto_ampBayes_averages (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ) :
    let m := (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0
    let q := (fun m => scalarChannelOverlap μ (lam * m))^[k + 2] 0
    let c := fun v : ℝ => max (-R) (min R v)
    let η := ampBayesDenoiser μ lam (k + 1)
    ∫ p : ℝ × ℝ, η (√lam * m * p.1 + √m * p.2) ^ 2 ∂μ.prod (gaussianReal 0 1) = q ∧
      ∫ p : ℝ × ℝ, η (√lam * m * p.1 + √m * p.2) * c p.1 ∂μ.prod (gaussianReal 0 1) = q ∧
      ∫ p : ℝ × ℝ, c p.1 ^ 2 ∂μ.prod (gaussianReal 0 1) = ∫ x, x ^ 2 ∂μ := by
  intro m q c η
  have hm0 : 0 ≤ m := (iterate_overlap_mem hμ hlam (k + 1)).1
  have hs0 : 0 ≤ lam * m := mul_nonneg hlam hm0
  have hq : q = scalarChannelOverlap μ (lam * m) := Function.iterate_succ_apply' _ _ _
  have hη (p : ℝ × ℝ) : η (√lam * m * p.1 + √m * p.2) =
      postMean[μ, (lam * m), (√(lam * m) * p.1 + p.2)] :=
    ampBayesDenoiser_succ_apply hlam hm0 p
  have hc : ∀ᵐ p ∂μ.prod (gaussianReal 0 1), c p.1 = p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
    obtain ⟨h1, h2⟩ := abs_le.1 hp
    simp [c, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hη, hq, ← scalarChannelOverlap_def]
  · rw [hq, ← integral_mul_scalarChannelPosteriorMean_eq_overlap
      (TauCeti.integrable_pow_of_ae_abs_le hμ 2) hs0]
    refine integral_congr_ae ?_
    filter_upwards [hc] with p hp
    rw [hp, hη, mul_comm]
  · refine (integral_congr_ae (g := fun p => p.1 ^ 2) (hc.mono fun p hp => by rw [hp])).trans ?_
    rw [integral_fun_fst (fun x : ℝ => x ^ 2), probReal_univ, one_smul]

/-- Joint convergence of the three empirical averages entering the matrix error. -/
private theorem tendsto_ampBayes_triple (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ) :
    let q := (fun m => scalarChannelOverlap μ (lam * m))^[k + 2] 0
    let c := fun v : ℝ => max (-R) (min R v)
    let f' := fun j x => (if j = 0 then 0 else √lam) * variance id (μ.tilted fun a =>
      (if j = 0 then 0 else √lam * x) * a -
        lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0 * a ^ 2 / 2)
    let est := fun (n : ℕ) (p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n × Fin n)) i =>
      ampBayesDenoiser μ lam (k + 1) (ampField lam (fun j _ => ampBayesDenoiser μ lam j)
        (fun j _ => f' j) (goeAction p.2) (WithLp.toLp 2 p.1) (k + 1) i)
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => μ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))).real
          {p | δ ≤ dist ((n : ℝ)⁻¹ * ∑ i, est n p i ^ 2,
            (n : ℝ)⁻¹ * ∑ i, est n p i * c (p.1 i), (n : ℝ)⁻¹ * ∑ i, c (p.1 i) ^ 2)
            (q, q, ∫ x, x ^ 2 ∂μ)}) atTop (𝓝 0) := by
  intro q c f' est
  obtain ⟨h1, h2, h3⟩ := tendsto_ampBayes_averages hμ hlam k
  have hR : 0 ≤ R := hμ.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hcR (v : ℝ) : |c v| ≤ R := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  set η := ampBayesDenoiser μ lam (k + 1) with hη
  have hηR (y : ℝ) : |η y| ≤ R := abs_denoiser_le hμ _ _
  have hηL : LipschitzWith (Real.toNNReal (√lam * R ^ 2)) η :=
    lipschitzWith_ampBayesDenoiser hμ (k + 1)
  have hηm : Measurable η := hηL.continuous.measurable
  have hav (ψ : ℝ × ℝ → ℝ) (hψm : Measurable ψ) (C : ℝ) (hψC : ∀ p, |ψ p| ≤ C) (L : ℝ≥0)
      (hψL : ∀ v, LipschitzWith L fun t => ψ (t, v)) (a : ℝ)
      (ha : ∫ p : ℝ × ℝ, ψ (√lam * (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0 * p.1 +
        √((fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0) * p.2, p.1)
          ∂μ.prod (gaussianReal 0 1) = a) :=
    (forall_tendsto_measureReal_le_dist_iff (y := a)
      (μ := fun n : ℕ => (Measure.pi fun _ : Fin n => μ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))))
      (X := fun (n : ℕ) (p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n × Fin n)) =>
        (n : ℝ)⁻¹ * ∑ i, ψ (ampField lam (fun j _ => ampBayesDenoiser μ lam j) (fun j _ => f' j)
          (goeAction p.2) (WithLp.toLp 2 p.1) (k + 1) i, p.1 i))).1 fun δ hδ => by
      subst ha
      exact tendsto_measureReal_ampField_denoiser hμ hlam k hψm hψC hψL hδ
  have hsq (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R) : |x ^ 2 - y ^ 2| ≤ 2 * R * |x - y| := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have hA := hav (fun t => η t.1 ^ 2) (by fun_prop) (R ^ 2)
    (fun t => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hηR _) 2)
    (Real.toNNReal (2 * R * (√lam * R ^ 2)))
    (fun _ => .of_dist_le_mul fun x y => by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, mul_assoc]
      refine (hsq _ _ (hηR x) (hηR y)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ √lam * R ^ 2)]
        using hηL.dist_le_mul x y) q h1
  have hB := hav (fun t => η t.1 * c t.2) (by fun_prop) (R * R)
    (fun t => by rw [abs_mul]; exact mul_le_mul (hηR _) (hcR _) (abs_nonneg _) hR)
    (Real.toNNReal (R * (√lam * R ^ 2)))
    (fun v => .of_dist_le_mul fun x y => by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← sub_mul, abs_mul, mul_comm,
        mul_assoc]
      refine mul_le_mul (hcR v) ?_ (abs_nonneg _) hR
      simpa [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ √lam * R ^ 2)]
        using hηL.dist_le_mul x y) q h2
  have hC := hav (fun t => c t.2 ^ 2) (by fun_prop) (R ^ 2)
    (fun t => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcR _) 2)
    0 (fun v => LipschitzWith.const (c v ^ 2)) (∫ x, x ^ 2 ∂μ) h3
  exact forall_tendsto_measureReal_le_dist_iff.2 fun δ hδ =>
    tendsto_measure_le_edist_prodMk hA (fun _ h => tendsto_measure_le_edist_prodMk hB hC h) hδ

/-- **The matrix error of Bayes-optimal approximate message passing** (Zdeborová,
(12.107)-(12.109)): with `xᵢ` the posterior means of the iterate `k + 1`, the average of
`(xᵢ xⱼ - x*ᵢ x*ⱼ)²` over all pairs converges in probability to `ρ² - q²`, where `ρ = 𝔼[x*²]` and
`q = m (k+2)` is the overlap of the estimator. The source writes `ρ² - m²`; its (12.108) omits the
square. -/
theorem tendsto_measureReal_ampField_matrix_sq_error (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let q := (fun m => scalarChannelOverlap μ (lam * m))^[k + 2] 0
    let f' := fun j x => (if j = 0 then 0 else √lam) * variance id (μ.tilted fun a =>
      (if j = 0 then 0 else √lam * x) * a -
        lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0 * a ^ 2 / 2)
    let est := fun (n : ℕ) (p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n × Fin n)) i =>
      ampBayesDenoiser μ lam (k + 1) (ampField lam (fun j _ => ampBayesDenoiser μ lam j)
        (fun j _ => f' j) (goeAction p.2) (WithLp.toLp 2 p.1) (k + 1) i)
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => μ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))).real
          {p | ε ≤ |((n : ℝ)⁻¹) ^ 2 * ∑ i, ∑ j, (est n p i * est n p j - p.1 i * p.1 j) ^ 2 -
            ((∫ x, x ^ 2 ∂μ) ^ 2 - q ^ 2)|})
      atTop (𝓝 0) := by
  intro q f' est
  set P := fun n : ℕ => (Measure.pi fun _ : Fin n => μ).prod
    (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))) with hP
  set c := fun v : ℝ => max (-R) (min R v) with hc
  set G := fun t : ℝ × ℝ × ℝ => t.1 ^ 2 - 2 * t.2.1 ^ 2 + t.2.2 ^ 2 with hG
  set X := fun (n : ℕ) p => ((n : ℝ)⁻¹ * ∑ i : Fin n, est n p i ^ 2,
    (n : ℝ)⁻¹ * ∑ i, est n p i * c (p.1 i), (n : ℝ)⁻¹ * ∑ i, c (p.1 i) ^ 2) with hX
  have hXlim : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (P n).real
      {p | δ ≤ dist (G (X n p)) (G (q, q, ∫ x, x ^ 2 ∂μ))}) atTop (𝓝 0) := by
    have h := tendsto_ampBayes_triple hμ hlam k
    refine forall_tendsto_measureReal_le_dist_iff.2 fun δ hδ => ?_
    exact tendsto_measure_le_edist_comp_of_continuousWithinAt (s := univ) (g := G)
      (forall_tendsto_measureReal_le_dist_iff.1 h) (fun _ _ => mem_univ _)
      (by fun_prop) hδ
  have hGq : G (q, q, ∫ x, x ^ 2 ∂μ) = (∫ x, x ^ 2 ∂μ) ^ 2 - q ^ 2 := by
    simp only [hG]; ring
  refine (hXlim ε hε).congr fun n => measureReal_congr ?_
  have hae : ∀ᵐ p ∂P n, ∀ i, c (p.1 i) = p.1 i := by
    refine Measure.quasiMeasurePreserving_fst.ae
      (p := fun v : Fin n → ℝ => ∀ i, c (v i) = v i) ?_
    filter_upwards [ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin n => μ)
      i).quasiMeasurePreserving.ae hμ] with x hx i
    obtain ⟨h1, h2⟩ := abs_le.1 (hx i)
    simp [hc, h1, h2]
  refine hae.mono fun p hp => ?_
  change ε ≤ dist (G (X n p)) _ ↔ ε ≤ |_|
  rw [Real.dist_eq, hGq]
  simp only [hG, hX, hp, Finset.sum_sum_sq_mul_sub_mul]
  ring_nf

end ProbabilityTheory
