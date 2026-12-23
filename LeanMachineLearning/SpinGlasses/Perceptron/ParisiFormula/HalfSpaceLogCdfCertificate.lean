/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Numerics.Interval.LogGaussianCdf

/-!
# A certified average of `log Φ (a z)` for the capacity of the half-space

The average of `log Φ (a z)` over a standard Gaussian `z`, for `a = 2329 / 2048`, is bounded from
above by interval arithmetic that the kernel evaluates (`decide +kernel`), with cells of length
`1 / 32` on `(-4, 3]`. The number `a` comes from a numerical search, which is not part of the proof.
`HalfSpaceCapacity.lean` uses this value for the margin `0`.

## Main results

* `integral_log_cdf_gaussianReal_mul_le`: the bound.
-/

public section

open MeasureTheory ProbabilityTheory Real Inclusion Inclusion.IntervalDyadicReal

namespace SpinGlasses

/-- `𝔼 log Φ (a z) ≤ -1.0867533` for `a = 2329 / 2048`. -/
theorem integral_log_cdf_gaussianReal_mul_le :
    ∫ z, Real.log (cdf (gaussianReal 0 1) (2329 / 2048 * z)) ∂gaussianReal 0 1 ≤
      -(4667570071 / 2 ^ 32) := by
  have h := integral_log_cdf_le_of_logGaussianCDFBound invSqrtTwoPiExplicit_mem 2329 0 (q := 2048)
    (by norm_num) 5 50 (-128) 224 (k := 32) (u := -4667570071) (by decide +kernel)
  simpa [neg_div] using h

end SpinGlasses
