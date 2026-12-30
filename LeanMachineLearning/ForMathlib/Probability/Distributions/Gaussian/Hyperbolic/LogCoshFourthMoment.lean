/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshLowerBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshQuadratic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzAffine
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# Bounds for the mean of `log cosh` by the second and the fourth moment

For a random variable `Y` with a finite fourth moment, the Taylor bound of `log cosh` gives
`𝔼 Y² / 2 - 𝔼 Y⁴ / 12 ≤ 𝔼 log cosh Y`. The inequality is strict if `Y` is not almost surely zero.
For a Gaussian variable with the variance `c` the lower bound is `c / 2 - c² / 4`.

The function `u ↦ log cosh √u` is strictly concave, so `𝔼 log cosh Y ≤ log cosh √(𝔼 Y²)`. This
upper bound needs only a second moment, and it is strict if `Y²` is not almost surely constant.

## Main results

* `MeasureTheory.integral_sq_half_sub_pow_four_lt_integral_log_cosh`: the strict inequality.
* `ProbabilityTheory.half_sub_sq_div_four_lt_integral_log_cosh_sqrt`: the Gaussian case.
* `MeasureTheory.integral_log_cosh_lt_log_cosh_sqrt`: the strict upper bound.
* `ProbabilityTheory.integral_log_cosh_sqrt_mul_lt`: its Gaussian case.
* `ProbabilityTheory.continuous_integral_log_cosh_sqrt`: the Gaussian mean is continuous in the
  variance.
-/

public section

open MeasureTheory ProbabilityTheory

/-- **The mean of `log cosh` and the first moments:** let `Y` have a finite fourth moment for a
finite measure, and let `Y` not be almost everywhere zero. Then
`(∫ Y²) / 2 - (∫ Y⁴) / 12 < ∫ log cosh Y`. -/
theorem MeasureTheory.integral_sq_half_sub_pow_four_lt_integral_log_cosh {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    (h0 : ¬ Y =ᵐ[μ] 0) :
    (∫ ω, Y ω ^ 2 ∂μ) / 2 - (∫ ω, Y ω ^ 4 ∂μ) / 12 < ∫ ω, Real.log (Real.cosh (Y ω)) ∂μ := by
  have h2 := (hY.mono_exponent (p := 2) (by norm_num)).integrable_sq
  have h4 : Integrable (fun ω => Y ω ^ 4) μ := by
    simpa [Even.pow_abs (by decide : Even 4)] using hY.integrable_norm_pow (by norm_num)
  have h1 : Integrable (fun ω => Real.log (Real.cosh (Y ω))) μ :=
    (Real.lipschitzWith_log_cosh.comp_memLp (by simp) hY).integrable (by norm_num)
  have h3 : Integrable (fun ω => Y ω ^ 2 / 2 - Y ω ^ 4 / 12) μ :=
    (h2.div_const 2).sub (h4.div_const 12)
  have key : 0 < ∫ ω, (Real.log (Real.cosh (Y ω)) - (Y ω ^ 2 / 2 - Y ω ^ 4 / 12)) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg
      (fun ω => sub_nonneg.2 (Real.sq_half_sub_pow_four_le_log_cosh _)) (h1.sub h3)).2 ?_
    refine pos_iff_ne_zero.2 fun h => h0 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
    by_contra h5
    exact hω (sub_pos.2 (Real.sq_half_sub_pow_four_lt_log_cosh h5)).ne'
  rw [integral_sub h1 h3, integral_sub (h2.div_const 2) (h4.div_const 12), integral_div,
    integral_div] at key
  exact sub_pos.1 key

/-- **The mean of `log cosh` and the second moment:** let `X` have a finite second moment for a
probability measure, and let `X²` not be almost everywhere constant. Then
`∫ log cosh X < log cosh √(∫ X²)`. This is the strict Jensen inequality for `u ↦ log cosh √u`. -/
theorem MeasureTheory.integral_log_cosh_lt_log_cosh_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (h2 : Integrable (fun ω => X ω ^ 2) μ) (hne : ¬∀ᵐ ω ∂μ, X ω ^ 2 = ∫ ω, X ω ^ 2 ∂μ) :
    ∫ ω, Real.log (Real.cosh (X ω)) ∂μ < Real.log (Real.cosh √(∫ ω, X ω ^ 2 ∂μ)) := by
  set m := ∫ ω, X ω ^ 2 ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun ω => sq_nonneg _
  have hs : 0 < √m := by
    refine Real.sqrt_pos.2 (hm0.lt_of_ne' fun e => hne ?_)
    rw [e]
    exact (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) h2).1 (hm ▸ e)
  have hsq : √m ^ 2 = m := Real.sq_sqrt hm0
  set c := Real.tanh √m / (2 * √m)
  have hle (x : ℝ) : Real.log (Real.cosh x) ≤ Real.log (Real.cosh √m) + c * (x ^ 2 - √m ^ 2) := by
    by_cases h : |x| = √m
    · rw [← h, sq_abs, Real.cosh_abs, sub_self]
      simp
    · exact (Real.log_cosh_lt_add_tanh_div_mul_sq_sub_sq hs h).le
  have hi2 : Integrable (fun ω => c * (X ω ^ 2 - √m ^ 2)) μ :=
    (h2.sub (integrable_const _)).const_mul c
  have hi1 : Integrable (fun ω => Real.log (Real.cosh √m) + c * (X ω ^ 2 - √m ^ 2)) μ :=
    (integrable_const _).add hi2
  have hi : Integrable (fun ω => Real.log (Real.cosh (X ω))) μ :=
    hi1.mono' (Real.continuous_log_cosh.comp_aestronglyMeasurable hX) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.log_nonneg (Real.one_le_cosh _))]
      exact hle _)
  have e : ∫ ω, (Real.log (Real.cosh √m) + c * (X ω ^ 2 - √m ^ 2)) ∂μ =
      Real.log (Real.cosh √m) := by
    rw [integral_add (integrable_const _) hi2, integral_const_mul,
      integral_sub h2 (integrable_const _)]
    simp [hsq, ← hm]
  refine ((integral_mono hi hi1 fun ω => hle _).trans_eq e).lt_of_ne fun h => hne ?_
  filter_upwards [(integral_eq_iff_of_ae_le hi hi1 (.of_forall fun ω => hle _)).1
    (h.trans e.symm)] with ω hω
  by_contra h'
  exact (Real.log_cosh_lt_add_tanh_div_mul_sq_sub_sq hs fun h => h' (by
    rw [← sq_abs, h, hsq])).ne hω

namespace ProbabilityTheory

/-- **The Gaussian mean of `log cosh`:** `c / 2 - c² / 4 < 𝔼 log cosh (√c G)` for `c > 0`. -/
theorem half_sub_sq_div_four_lt_integral_log_cosh_sqrt {c : ℝ} (hc : 0 < c) :
    c / 2 - c ^ 2 / 4 < ∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 := by
  have hY : MemLp (fun x : ℝ => √c * x) 4 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 4 (by norm_num)).const_mul _
  have h := integral_sq_half_sub_pow_four_lt_integral_log_cosh hY fun h => ?_
  · have e : √c ^ 4 = c ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc.le]
    simp only [mul_pow, integral_const_mul, integral_sq_gaussianReal_zero_one,
      integral_pow_four_gaussianReal_zero_one, e, Real.sq_sqrt hc.le] at h
    linarith
  · have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    obtain ⟨x, hx, hx0⟩ := (h.and (Measure.ae_ne (gaussianReal 0 1) 0)).exists
    exact mul_ne_zero (Real.sqrt_pos.2 hc).ne' hx0 hx

/-- The Gaussian mean of `log cosh`: `c / 2 - c² / 4 ≤ 𝔼 log cosh (√c G)` for `c ≥ 0`. -/
theorem half_sub_sq_div_four_le_integral_log_cosh_sqrt {c : ℝ} (hc : 0 ≤ c) :
    c / 2 - c ^ 2 / 4 ≤ ∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · exact (half_sub_sq_div_four_lt_integral_log_cosh_sqrt hc).le

/-- **An upper bound for the Gaussian mean of `log cosh`:** `𝔼 log cosh (√c G) < log cosh √c` for
`c > 0`. -/
theorem integral_log_cosh_sqrt_mul_lt {c : ℝ} (hc : 0 < c) :
    ∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 < Real.log (Real.cosh √c) := by
  have e : ∫ x, (√c * x) ^ 2 ∂gaussianReal 0 1 = c := by
    simp only [mul_pow, Real.sq_sqrt hc.le, integral_const_mul,
      integral_sq_gaussianReal_zero_one, mul_one]
  have h := integral_log_cosh_lt_log_cosh_sqrt (μ := gaussianReal 0 1) (X := fun x => √c * x)
    (by fun_prop) ((memLp_id_gaussianReal 2).const_mul √c).integrable_sq fun h => ?_
  · rwa [e] at h
  · have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    obtain ⟨x, h1, h2, h3⟩ := (h.and ((Measure.ae_ne (gaussianReal 0 1) 1).and
      (Measure.ae_ne (gaussianReal 0 1) (-1)))).exists
    rw [e, mul_pow, Real.sq_sqrt hc.le] at h1
    exact (sq_eq_one_iff.1 (mul_left_cancel₀ hc.ne' (h1.trans (mul_one c).symm))).elim h2 h3

/-- The Gaussian mean `𝔼 log cosh (√c G)` is continuous in the variance `c`. -/
theorem continuous_integral_log_cosh_sqrt :
    Continuous fun c : ℝ => ∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 := by
  simpa only [add_zero, Function.comp_def] using (continuous_integral_comp_mul_add
    (μ := gaussianReal 0 1) ((memLp_id_gaussianReal 2).integrable (by norm_num))
    Real.lipschitzWith_log_cosh).comp (by fun_prop : Continuous fun c : ℝ => (√c, (0 : ℝ)))

end ProbabilityTheory
