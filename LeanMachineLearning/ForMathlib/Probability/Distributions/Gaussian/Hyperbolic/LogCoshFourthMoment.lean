/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshBoundsNearZero
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshSqrt
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzAffine
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import Mathlib.Analysis.Convex.Integral

/-!
# Bounds for the mean of `log cosh` by the second and the fourth moment

For a random variable `Y` with a finite fourth moment, the Taylor bound of `log cosh` gives
`𝔼 Y² / 2 - 𝔼 Y⁴ / 12 ≤ 𝔼 log cosh Y`. The inequality is strict if `Y` is not almost surely zero.
For a Gaussian variable with the variance `c` the lower bound is `c / 2 - c² / 4`.

The function `u ↦ log cosh (β √u + h)` is strictly concave for `β > 0` and `h ≥ 0`, so
`𝔼 log cosh (β Y + h) ≤ log cosh (β √(𝔼 Y²) + h)`. This upper bound needs only a second moment, and
it is strict if `Y²` is not almost surely constant.

## Main results

* `MeasureTheory.integral_sq_half_sub_pow_four_lt_integral_log_cosh`: the strict inequality.
* `ProbabilityTheory.half_sub_sq_div_four_lt_integral_log_cosh_sqrt`: the Gaussian case.
* `ProbabilityTheory.integral_log_cosh_mul_gaussianReal_le`: the Gaussian upper bound with one more
  term, `𝔼 log cosh (t Z) ≤ t² / 2 - t⁴ / 4 + t⁶ / 3`.
* `MeasureTheory.integral_log_cosh_mul_add_lt`: the strict upper bound.
* `ProbabilityTheory.integral_log_cosh_mul_add_gaussianReal_lt`: its Gaussian case.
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

/-- **The expansion of the Gaussian mean of `log cosh`, as an upper bound:** for a standard Gaussian
variable `Z` and every real `t`, `𝔼 log cosh (t Z) ≤ t² / 2 - t⁴ / 4 + t⁶ / 3`. -/
theorem ProbabilityTheory.integral_log_cosh_mul_gaussianReal_le (t : ℝ) :
    ∫ z, Real.log (Real.cosh (t * z)) ∂gaussianReal 0 1 ≤ t ^ 2 / 2 - t ^ 4 / 4 + t ^ 6 / 3 := by
  have hi (k : ℕ) (c : ℝ) := (TauCeti.integrable_pow_gaussianReal 0 1 k).const_mul c
  have h6 : ∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1 = 15 := by
    rw [integral_pow_add_two_gaussianReal 4, integral_pow_four_gaussianReal_zero_one]; norm_num
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => Real.log_cosh_nonneg _)
    (((hi 2 (t ^ 2 / 2)).sub (hi 4 (t ^ 4 / 12))).add (hi 6 (t ^ 6 / 45)))
    (ae_of_all _ fun z => ?_)).trans_eq ?_
  · refine (Real.log_cosh_le_sq_half_sub_pow_four_add_pow_six (t * z)).trans_eq ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · rw [integral_add' ((hi 2 _).sub (hi 4 _)) (hi 6 _), integral_sub' (hi 2 _) (hi 4 _)]
    simp only [integral_const_mul, integral_sq_gaussianReal_zero_one,
      integral_pow_four_gaussianReal_zero_one, h6]
    ring

/-- **The mean of `log cosh` and the second moment:** let `X` have a finite second moment for a
probability measure, let `X²` not be almost everywhere constant, and let `β > 0` and `h ≥ 0`. Then
`∫ log cosh (β X + h) < log cosh (β √(∫ X²) + h)`. This is the strict Jensen inequality for the
strictly concave function `u ↦ log cosh (β √u + h)`. -/
theorem MeasureTheory.integral_log_cosh_mul_add_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h)
    (hX : MemLp X 2 μ) (hne : ¬∀ᵐ ω ∂μ, X ω ^ 2 = ∫ ω, X ω ^ 2 ∂μ) :
    ∫ ω, Real.log (Real.cosh (β * X ω + h)) ∂μ <
      Real.log (Real.cosh (β * √(∫ ω, X ω ^ 2 ∂μ) + h)) := by
  have hi (Y : Ω → ℝ) (hY : MemLp Y 2 μ) :
      Integrable (fun ω => Real.log (Real.cosh (β * Y ω + h))) μ :=
    (Real.lipschitzWith_log_cosh.comp_memLp (by simp)
      ((hY.const_mul β).add (memLp_const h))).integrable (by norm_num)
  have hX' : MemLp (fun ω => √(X ω ^ 2)) 2 μ := by
    simpa only [Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs] using hX.norm
  have key := (Real.strictConcaveOn_log_cosh_mul_sqrt_add hβ hh).ae_eq_const_or_lt_map_average
    Real.continuous_log_cosh_mul_sqrt_add.continuousOn isClosed_Ici
    (.of_forall fun ω => sq_nonneg (X ω)) hX.integrable_sq (hi _ hX')
  simp only [average_eq_integral] at key
  exact (integral_mono (hi X hX) (hi _ hX') fun ω =>
    Real.log_cosh_mul_add_le_log_cosh_mul_sqrt_sq_add hβ.le hh _).trans_lt
      (key.resolve_left hne)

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

/-- **An upper bound for the Gaussian mean of `log cosh`:** for `β > 0` and `h ≥ 0`,
`𝔼 log cosh (β G + h) < log cosh (β + h)`. -/
theorem integral_log_cosh_mul_add_gaussianReal_lt {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    ∫ x, Real.log (Real.cosh (β * x + h)) ∂gaussianReal 0 1 < Real.log (Real.cosh (β + h)) := by
  have h1 := integral_log_cosh_mul_add_lt hβ hh (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    fun h => ?_
  · simpa [integral_sq_gaussianReal_zero_one] using h1
  · have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    obtain ⟨x, h1, h2, h3⟩ := (h.and ((Measure.ae_ne (gaussianReal 0 1) 1).and
      (Measure.ae_ne (gaussianReal 0 1) (-1)))).exists
    simp only [id, integral_sq_gaussianReal_zero_one] at h1
    exact (sq_eq_one_iff.1 h1).elim h2 h3

/-- The Gaussian mean `𝔼 log cosh (√c G)` is continuous in the variance `c`. -/
theorem continuous_integral_log_cosh_sqrt :
    Continuous fun c : ℝ => ∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 := by
  simpa only [add_zero, Function.comp_def] using (continuous_integral_comp_mul_add
    (μ := gaussianReal 0 1) ((memLp_id_gaussianReal 2).integrable (by norm_num))
    Real.lipschitzWith_log_cosh).comp (by fun_prop : Continuous fun c : ℝ => (√c, (0 : ℝ)))

end ProbabilityTheory
