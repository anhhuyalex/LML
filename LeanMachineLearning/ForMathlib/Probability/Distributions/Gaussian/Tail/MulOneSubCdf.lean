/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The Gaussian tail decays faster than `1 / x`

With `Φ` the distribution function of the standard Gaussian law, `x * (1 - Φ x)` tends to `0` as
`x → ∞`: for `x > 0` it lies between `0` and the density at `x`.
-/

public section

open Filter
open scoped Topology

namespace ProbabilityTheory

/-- `x * (1 - Φ x)` tends to `0` at `+∞`, where `Φ` is the standard Gaussian distribution
function. -/
theorem tendsto_mul_one_sub_cdf_gaussianReal_atTop :
    Tendsto (fun x : ℝ => x * (1 - cdf (gaussianReal 0 1) x)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    ((TauCeti.Probability.tendsto_gaussianPDFReal_cocompact 0 1).mono_left atTop_le_cocompact)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx (sub_nonneg.2 (cdf_le_one _ x))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h := TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div hx
    rw [mul_comm]
    exact ((lt_div_iff₀ hx).1 h).le

end ProbabilityTheory
