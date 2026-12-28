/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathConjugate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogCoshShift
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
  lift H to NNReal using hH
  have h := mul_add_integral_abs_sub_log_two_le_integral_log_cosh
    (μ := gaussianReal 0 H) ((memLp_id_gaussianReal 1).integrable le_rfl) hm e
  have e1 : gaussianReal 0 H = (gaussianReal 0 1).map (√(H : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt H.coe_nonneg).symm
  rw [TauCeti.Probability.integral_abs_gaussianReal, e1, integral_map (by fun_prop)
    (Measurable.aestronglyMeasurable (by fun_prop))] at h
  simpa only [add_comm e] using h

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
