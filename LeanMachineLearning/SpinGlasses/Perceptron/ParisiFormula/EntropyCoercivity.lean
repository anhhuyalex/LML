/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathConjugate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The entropy of a path close to one

The entropy of a path `q` at the magnetization `m` is the supremum over the field paths. This file
gives a lower bound for it by the constant field paths. The entropy is at least
`(1 - |m|) √(2 H / π) - log 2 - H (1 - ∫₀¹ q) / 2` for every `H ≥ 0`. So it tends to infinity if
the integral of the path tends to `1`, at the rate `(1 - |m|)² / (π (1 - ∫₀¹ q))`.

## Main results

* `ProbabilityTheory.mul_add_sqrt_sub_log_two_le_integral_log_cosh`: a lower bound for the mean of
  `log cosh (e + √H G)` with a linear term in `e`.
* `SpinGlasses.sqrt_sub_le_stepPathConjugate_magnetization`: the lower bound for each `H`.
* `SpinGlasses.sq_div_sub_le_stepPathConjugate_magnetization`: the bound for the best `H`.
* `SpinGlasses.stepPathConjugate_magnetization_eq_top`: the entropy is infinite if the integral of
  the path is `1`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

/-- **A lower bound for the mean of** `log cosh (e + √H G)`, where `G` is a standard Gaussian
variable: for `|m| ≤ 1` it is at least `e m + (1 - |m|) √(2 H / π) - log 2`. -/
theorem mul_add_sqrt_sub_log_two_le_integral_log_cosh {m H : ℝ} (hm : |m| ≤ 1) (hH : 0 ≤ H)
    (e : ℝ) : e * m + (1 - |m|) * √(2 * H / Real.pi) - Real.log 2 ≤
      ∫ y, Real.log (Real.cosh (e + √H * y)) ∂gaussianReal 0 1 := by
  have hi : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : Integrable (fun y => e + √H * y) (gaussianReal 0 1) :=
    (integrable_const e).add (hi.const_mul _)
  -- the mean of the absolute value is at least `|e|` and at least the value for `e = 0`
  have h2 : |e| ≤ ∫ y, |e + √H * y| ∂gaussianReal 0 1 := by
    have := abs_integral_le_integral_abs (f := fun y => e + √H * y) (μ := gaussianReal 0 1)
    rwa [integral_add (integrable_const e) (hi.const_mul _), integral_const_mul,
      integral_id_gaussianReal, mul_zero, add_zero, integral_const, probReal_univ, one_smul] at this
  have h3 : √(2 * H / Real.pi) ≤ ∫ y, |e + √H * y| ∂gaussianReal 0 1 := by
    rcases hH.eq_or_lt with rfl | hH
    · simp
    have h4 := integral_norm_le_integral_norm_const_add hi (e / √H)
    simp only [Real.norm_eq_abs, TauCeti.Probability.integral_abs_gaussianReal] at h4
    calc √(2 * H / Real.pi) = √H * √(2 * ((1 : NNReal) : ℝ) / Real.pi) := by
          rw [← Real.sqrt_mul hH.le]
          congr 1
          simp
          ring
      _ ≤ √H * ∫ y, |e / √H + y| ∂gaussianReal 0 1 := by gcongr
      _ = ∫ y, |e + √H * y| ∂gaussianReal 0 1 := by
          rw [← integral_const_mul]
          congr 1 with y
          have hs := Real.sqrt_pos.2 hH
          nth_rw 1 [← abs_of_pos hs]
          rw [← abs_mul, mul_add, mul_div_cancel₀ _ hs.ne']
  have h5 : e * m ≤ |m| * |e| := by
    rw [mul_comm, ← abs_mul]
    exact le_abs_self _
  have h6 : (∫ y, |e + √H * y| ∂gaussianReal 0 1) - Real.log 2 ≤
      ∫ y, Real.log (Real.cosh (e + √H * y)) ∂gaussianReal 0 1 := by
    have h7 : Integrable (fun y => |e + √H * y| - Real.log 2) (gaussianReal 0 1) :=
      h1.abs.sub (integrable_const _)
    have h8 := integral_mono h7 (Real.lipschitzWith_log_cosh.integrable_comp h1) fun y => by
      have := Real.abs_le_log_two_mul_cosh (e + √H * y)
      rw [Real.log_mul two_ne_zero (Real.cosh_pos _).ne'] at this
      exact sub_le_iff_le_add'.2 this
    simpa [integral_sub h1.abs (integrable_const _)] using h8
  nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg m),
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hm)]

end ProbabilityTheory

namespace SpinGlasses

variable {m : ℝ}

/-- **The entropy is large if the integral of the path is close to** `1`. For `m ∈ [-1, 1]` and
every `H ≥ 0`, the entropy at the magnetization `m` is at least
`(1 - |m|) √(2 H / π) - log 2 - H (1 - ∫₀¹ q) / 2`. This is the bound of the constant field path
`H`. No condition on the function `q` is needed. -/
theorem sqrt_sub_le_stepPathConjugate_magnetization (hm : |m| ≤ 1) {H : ℝ} (hH : 0 ≤ H)
    (q : ℝ → ℝ) :
    (((1 - |m|) * √(2 * H / Real.pi) - Real.log 2 - H * (1 - ∫ u in (0 : ℝ)..1, q u) / 2 : ℝ) :
      EReal) ≤ stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_stepPathConjugate _ q (isStepPath_const hH))
  have h1 : (1 - |m|) * √(2 * H / Real.pi) - Real.log 2 - H / 2 ≤
      magnetizationFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else H) m := by
    rw [magnetizationFieldFunctional_def]
    refine le_ciInf fun e => ?_
    have := mul_add_sqrt_sub_log_two_le_integral_log_cosh hm hH e
    simp only [isingFieldFunctionalWithField_def, parisiRecursion_succ, parisiRecursion_zero,
      Nat.cast_zero, logMeanExp_zero, zero_add, one_ne_zero, ite_true, ite_false, sub_zero]
    linarith
  have h2 : ∫ u in (0 : ℝ)..1, stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else H) u * q u =
      H * ∫ u in (0 : ℝ)..1, q u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [stepPath_const H hu.1]
  rw [h2]
  linarith

/-- **The entropy grows at least like** `(1 - |m|)² / (π (1 - ∫₀¹ q))` if the integral of the path
tends to `1`. -/
theorem sq_div_sub_le_stepPathConjugate_magnetization (hm : |m| ≤ 1) {q : ℝ → ℝ}
    (hq : ∫ u in (0 : ℝ)..1, q u < 1) :
    (((1 - |m|) ^ 2 / (Real.pi * (1 - ∫ u in (0 : ℝ)..1, q u)) - Real.log 2 : ℝ) : EReal) ≤
      stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q := by
  set A := 1 - ∫ u in (0 : ℝ)..1, q u with hA
  have hA0 : 0 < A := sub_pos.2 hq
  have hm0 := sub_nonneg.2 hm
  have h := sqrt_sub_le_stepPathConjugate_magnetization hm
    (H := 2 * (1 - |m|) ^ 2 / (Real.pi * A ^ 2)) (by positivity) q
  have e : √(2 * (2 * (1 - |m|) ^ 2 / (Real.pi * A ^ 2)) / Real.pi) =
      2 * (1 - |m|) / (Real.pi * A) := by
    rw [show 2 * (2 * (1 - |m|) ^ 2 / (Real.pi * A ^ 2)) / Real.pi =
      (2 * (1 - |m|) / (Real.pi * A)) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [← hA, e] at h
  convert h using 2
  field_simp
  ring

/-- **The entropy is infinite if the integral of the path is at least** `1` and `|m| < 1`. -/
theorem stepPathConjugate_magnetization_eq_top (hm : |m| < 1) {q : ℝ → ℝ}
    (hq : 1 ≤ ∫ u in (0 : ℝ)..1, q u) :
    stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
  have hm0 := sub_pos.2 hm
  set x := (|y| + Real.log 2 + 1) / (1 - |m|) with hx
  have hx0 : 0 ≤ x := by positivity
  refine (EReal.coe_lt_coe_iff.2 ?_).trans_le
    (sqrt_sub_le_stepPathConjugate_magnetization hm.le (H := Real.pi * x ^ 2 / 2) (by positivity) q)
  have e : √(2 * (Real.pi * x ^ 2 / 2) / Real.pi) = x := by
    rw [show 2 * (Real.pi * x ^ 2 / 2) / Real.pi = x ^ 2 by field_simp]
    exact Real.sqrt_sq hx0
  have h1 : (1 - |m|) * x = |y| + Real.log 2 + 1 := mul_div_cancel₀ _ hm0.ne'
  have h2 : Real.pi * x ^ 2 / 2 * (1 - ∫ u in (0 : ℝ)..1, q u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hq)
  rw [e, h1]
  linarith [le_abs_self y]

end SpinGlasses
