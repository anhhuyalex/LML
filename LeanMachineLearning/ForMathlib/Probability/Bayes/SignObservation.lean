/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.ObservationExchange
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropySqrt
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhCritical
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Bayes.ConditionalMeanComparison
import LeanMachineLearning.ForMathlib.Probability.UniformOn

/-!
# The information of a random sign

Let the sign `u = ±1` have the density `1 + δ u k x` with respect to the uniform law, given the
parameter `x`, where `|k| ≤ 1`. Its predictive density given the data `r` is `1 + δ u m r`, where
`m r = E[k x | r]` is the posterior mean. So the information of `u` is the mean of
`log 2 - H ((1 + δ m r) / 2)`, where `H` is the binary entropy. For small `δ` it is
`δ ^ 2 E[(m r) ^ 2] / 2` up to an error of the order `δ ^ 4`.

## Main results

* `ProbabilityTheory.observationInformation_sign`: the information of the sign.
* `ProbabilityTheory.observationInformation_sign_le`: the upper bound by the mean square of the
  posterior mean.
* `ProbabilityTheory.integral_observationInformation_sign_le`: this bound for a random design.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R] {μ : Measure X} {τ : Measure R}
  {A : R → X → ℝ} {k : X → ℝ} {δ : ℝ}

/-- **The information of a random sign** with the density `1 + δ u k x`, for data with the density
`A r x`. It is the mean of `log 2 - H ((1 + δ m r) / 2)`, where `m r` is the posterior mean of `k`
and `H` is the binary entropy. -/
theorem observationInformation_sign (hk : Measurable k) {K : ℝ} (hkK : ∀ x, |k x| ≤ K) (δ : ℝ) :
    observationInformation τ μ (uniformOn (univ : Set ℤˣ)) A
        (fun u x => 1 + δ * ((u : ℤ) : ℝ) * k x) =
      ∫ r, (∫ x, A r x ∂μ) *
        (log 2 - binEntropy ((1 + δ * ((∫ x, k x * A r x ∂μ) / ∫ x, A r x ∂μ)) / 2)) ∂τ := by
  rw [observationInformation_def]
  refine integral_congr_ae (.of_forall fun r => ?_)
  beta_reduce
  by_cases h0 : ∫ x, A r x ∂μ = 0
  · simp [h0]
  have hA : Integrable (A r) μ := .of_integral_ne_zero h0
  have hkA : Integrable (fun x => k x * A r x) μ :=
    hA.bdd_mul (c := K) hk.aestronglyMeasurable (.of_forall hkK)
  have hm (u : ℤˣ) : (∫ x, (1 + δ * ((u : ℤ) : ℝ) * k x) * A r x ∂μ) / ∫ x, A r x ∂μ =
      1 + δ * ((u : ℤ) : ℝ) * ((∫ x, k x * A r x ∂μ) / ∫ x, A r x ∂μ) := by
    simp only [add_mul, one_mul, mul_assoc]
    rw [integral_add hA ((hkA.const_mul _).const_mul _)]
    simp only [integral_const_mul, add_div, div_self h0]
    ring
  simp only [hm]
  rw [integral_units_uniformOn_eq, binEntropy_one_add_div_two]
  simp only [smul_eq_mul, Units.val_one, Int.cast_one, mul_one, Units.val_neg, Int.cast_neg,
    mul_neg, neg_mul, ← sub_eq_add_neg]
  ring

/-- **The information of a weak random sign is at most half the mean square of its predicted bias**,
up to an error of the order `δ ^ 4`. -/
theorem observationInformation_sign_le [SFinite μ]
    (hA : Measurable (Function.uncurry A)) (hA0 : ∀ r x, 0 ≤ A r x)
    (hAi : Integrable (fun p : R × X => A p.1 p.2) (τ.prod μ)) (hk : Measurable k)
    (hk1 : ∀ x, |k x| ≤ 1) (hδ : |δ| ≤ 1 / 2) :
    observationInformation τ μ (uniformOn (univ : Set ℤˣ)) A
        (fun u x => 1 + δ * ((u : ℤ) : ℝ) * k x) ≤
      δ ^ 2 / 2 * ∫ r, (∫ x, A r x ∂μ) * ((∫ x, k x * A r x ∂μ) / ∫ x, A r x ∂μ) ^ 2 ∂τ +
        3 * δ ^ 4 * ∫ r, ∫ x, A r x ∂μ ∂τ := by
  rw [observationInformation_sign hk hk1]
  have hm := measurable_integral_mul_div_integral (μ := μ) hA hk
  have hm1 (r : R) := abs_integral_mul_div_integral_le (μ := μ) hk1 zero_le_one (hA0 r)
  obtain ⟨m, hmm⟩ : ∃ m : R → ℝ, m = fun r => (∫ x, k x * A r x ∂μ) / ∫ x, A r x ∂μ := ⟨_, rfl⟩
  have hm' (r : R) : (∫ x, k x * A r x ∂μ) / ∫ x, A r x ∂μ = m r := by rw [hmm]
  simp only [hm'] at hm hm1 ⊢
  have hZ := hAi.integral_prod_left
  have hi : Integrable (fun r => (∫ x, A r x ∂μ) * m r ^ 2) τ :=
    hZ.mul_bdd (c := 1) (hm.pow_const 2).aestronglyMeasurable (.of_forall fun r => by
      rw [norm_pow, norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hm1 r))
  have hδm (r : R) : |δ * m r| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg δ) (hm1 r)).trans hδ
  have hb (r : R) : log 2 - binEntropy ((1 + δ * m r) / 2) ≤ δ ^ 2 / 2 * m r ^ 2 + 3 * δ ^ 4 := by
    have h := (abs_le.1 (abs_binEntropy_half_add_sub_le (hδm r))).1
    have h4 : (δ * m r) ^ 4 ≤ δ ^ 4 := by
      rw [mul_pow]
      refine mul_le_of_le_one_right (by positivity) ?_
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hm1 r)
    linarith [mul_pow δ (m r) 2]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hZ.const_mul _)]
  refine integral_mono (hZ.mul_bdd (c := log 2) ?_ (.of_forall fun r => ?_))
    ((hi.const_mul _).add (hZ.const_mul _)) fun r => ?_
  · exact (by fun_prop : Measurable _).aestronglyMeasurable
  · have h := abs_le.1 (hδm r)
    rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.2 binEntropy_le_log_two)]
    exact sub_le_self _ (binEntropy_nonneg (by linarith) (by linarith))
  · have h := mul_le_mul_of_nonneg_left (hb r) (integral_nonneg (hA0 r) : 0 ≤ ∫ x, A r x ∂μ)
    beta_reduce
    linarith

/-- **The information of a weak random sign for a random design.** The density `A ω` of the data
and the bias `k ω` of the sign depend on a design `ω` that is known. -/
theorem integral_observationInformation_sign_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [SFinite τ] {A : Ω → R → X → ℝ}
    (hA : Measurable fun z : (Ω × R) × X => A z.1.1 z.1.2 z.2) (hA0 : ∀ ω r x, 0 ≤ A ω r x)
    (hA1 : ∀ ω x, ∫ r, A ω r x ∂τ = 1) {k : Ω → X → ℝ} (hk : Measurable (Function.uncurry k))
    (hk1 : ∀ ω x, |k ω x| ≤ 1) (hδ : |δ| ≤ 1 / 2) :
    ∫ ω, observationInformation τ μ (uniformOn (univ : Set ℤˣ)) (A ω)
        (fun u x => 1 + δ * ((u : ℤ) : ℝ) * k ω x) ∂P ≤
      δ ^ 2 / 2 * ∫ ω, ∫ r, (∫ x, A ω r x ∂μ) *
        ((∫ x, k ω x * A ω r x ∂μ) / ∫ x, A ω r x ∂μ) ^ 2 ∂τ ∂P + 3 * δ ^ 4 := by
  have hAω (ω : Ω) : Measurable (Function.uncurry (A ω)) :=
    hA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hAi (ω : Ω) := integrable_uncurry_of_integral_eq_one (μ := μ) (hAω ω) (hA0 ω) (hA1 ω)
  have hmass (ω : Ω) := integral_integral_eq_measureReal_univ (μ := μ) (hAω ω) (hA0 ω) (hA1 ω)
  have hm : Measurable fun s : Ω × R =>
      (∫ x, k s.1 x * A s.1 s.2 x ∂μ) / ∫ x, A s.1 s.2 x ∂μ :=
    ((hk.comp (measurable_fst.fst.prodMk measurable_snd)).mul hA).integral_prod_right'.div
      hA.integral_prod_right'
  have hsq : Integrable (fun ω => ∫ r, (∫ x, A ω r x ∂μ) *
      ((∫ x, k ω x * A ω r x ∂μ) / ∫ x, A ω r x ∂μ) ^ 2 ∂τ) P := by
    refine .of_bound (hA.integral_prod_right'.mul
      (hm.pow_const 2)).integral_prod_right'.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    refine (norm_integral_le_of_norm_le (hAi ω).integral_prod_left
      (.of_forall fun r => ?_)).trans_eq ((hmass ω).trans probReal_univ)
    have hZ : 0 ≤ ∫ x, A ω r x ∂μ := integral_nonneg (hA0 ω r)
    rw [norm_mul, norm_pow, norm_of_nonneg hZ]
    exact mul_le_of_le_one_right hZ (pow_le_one₀ (norm_nonneg _)
      (abs_integral_mul_div_integral_le (hk1 ω) zero_le_one (hA0 ω r)))
  have hI := integrable_observationInformation (P := P) (μ := μ) (τ := τ)
    (ρ := uniformOn (univ : Set ℤˣ)) hA hA0 hA1 (b := 2)
    (q := fun ω u x => 1 + δ * ((u : ℤ) : ℝ) * k ω x) ?_ fun ω u x => ?_
  · rw [← integral_const_mul]
    calc _ ≤ ∫ ω, (δ ^ 2 / 2 * ∫ r, (∫ x, A ω r x ∂μ) *
          ((∫ x, k ω x * A ω r x ∂μ) / ∫ x, A ω r x ∂μ) ^ 2 ∂τ + 3 * δ ^ 4) ∂P := by
          refine integral_mono hI ((hsq.const_mul _).add (integrable_const _)) fun ω => ?_
          refine (observationInformation_sign_le (hAω ω) (hA0 ω) (hAi ω)
            (k := k ω) (hk.comp measurable_prodMk_left) (hk1 ω) hδ).trans_eq ?_
          rw [hmass ω, probReal_univ, mul_one]
      _ = _ := by simp [integral_add (hsq.const_mul _) (integrable_const _)]
  · have hu : Measurable fun u : ℤˣ => ((u : ℤ) : ℝ) := .of_discrete
    exact ((hu.comp measurable_fst.snd).const_mul δ).mul
      (hk.comp (measurable_fst.fst.prodMk measurable_snd)) |>.const_add 1
  · have h : |δ * ((u : ℤ) : ℝ) * k ω x| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]
      exact (mul_le_of_le_one_right (abs_nonneg δ) (hk1 ω x)).trans (hδ.trans (by norm_num))
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]

end ProbabilityTheory
