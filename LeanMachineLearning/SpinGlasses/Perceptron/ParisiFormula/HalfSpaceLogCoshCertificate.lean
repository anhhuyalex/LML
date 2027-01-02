/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Numerics.Interval.LogOneAddExp

/-!
# Certified averages of `log (2 cosh (b z))` for the capacity of the half-space

The averages `𝔼 log (2 cosh (b z))` over a standard Gaussian `z`, for three rational numbers `b`
near `1.605`, are enclosed by interval arithmetic that the kernel evaluates (`decide +kernel`), with
cells of length `1 / 32` on `(0, 3]`. The three numbers come from a numerical search, which is not
part of the proof. `HalfSpaceCapacity.lean` uses these values for the margin `0`.

## Main results

* `integral_log_two_mul_cosh_mem_Icc_left`, `integral_log_two_mul_cosh_mem_Icc_middle` and
  `integral_log_two_mul_cosh_mem_Icc_right`: the three averages.
-/

public section

open MeasureTheory ProbabilityTheory Real Inclusion Inclusion.IntervalDyadicReal

namespace SpinGlasses

/-- `𝔼 log (2 cosh (b z))` for `b = 3275 / 2048`: about `1.4628975`. -/
theorem integral_log_two_mul_cosh_mem_Icc_left :
    ∫ z, Real.log (2 * Real.cosh (3275 / 2048 * z)) ∂gaussianReal 0 1 ∈
      Set.Icc (6283089902 / 2 ^ 32 : ℝ) (6283104264 / 2 ^ 32) := by
  simpa using integral_log_two_mul_cosh_mem_Icc invSqrtTwoPiExplicit_mem (p := 3275) (by norm_num)
    0 2048 5 50 96 (k := 32) (l := 6283089902) (u := 6283104264) (by decide +kernel)

/-- `𝔼 log (2 cosh (b z))` for `b = 3287 / 2048`: about `1.4669968`. -/
theorem integral_log_two_mul_cosh_mem_Icc_middle :
    ∫ z, Real.log (2 * Real.cosh (3287 / 2048 * z)) ∂gaussianReal 0 1 ∈
      Set.Icc (6300696171 / 2 ^ 32 : ℝ) (6300710621 / 2 ^ 32) := by
  simpa using integral_log_two_mul_cosh_mem_Icc invSqrtTwoPiExplicit_mem (p := 3287) (by norm_num)
    0 2048 5 50 96 (k := 32) (l := 6300696171) (u := 6300710621) (by decide +kernel)

/-- `𝔼 log (2 cosh (b z))` for `b = 3299 / 2048`: about `1.4710994`. -/
theorem integral_log_two_mul_cosh_mem_Icc_right :
    ∫ z, Real.log (2 * Real.cosh (3299 / 2048 * z)) ∂gaussianReal 0 1 ∈
      Set.Icc (6318316613 / 2 ^ 32 : ℝ) (6318331151 / 2 ^ 32) := by
  simpa using integral_log_two_mul_cosh_mem_Icc invSqrtTwoPiExplicit_mem (p := 3299) (by norm_num)
    0 2048 5 50 96 (k := 32) (l := 6318316613) (u := 6318331151) (by decide +kernel)

end SpinGlasses
