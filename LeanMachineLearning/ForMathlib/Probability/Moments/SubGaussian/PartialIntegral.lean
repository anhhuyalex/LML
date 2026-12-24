/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean of a sub-Gaussian variable over one of two independent parts

Let `F (x, y)` be sub-Gaussian for two independent variables `x` and `y`. Then the mean over `y`,
which is the conditional expectation given `x`, is sub-Gaussian with the same variance proxy. This
is Jensen's inequality for `exp (t F)`. The corresponding statement for the variance is
`ProbabilityTheory.variance_integral_prod_right_le_variance`.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.integral_prod_right`: the mean over the second variable.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **The mean over the second variable is sub-Gaussian,** with the same variance proxy. -/
theorem HasSubgaussianMGF.integral_prod_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν] {F : X × Y → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF F c (μ.prod ν)) :
    HasSubgaussianMGF (fun x => ∫ y, F (x, y) ∂ν) c μ := by
  have hF : AEStronglyMeasurable (fun x => ∫ y, F (x, y) ∂ν) μ :=
    h.integrable.aestronglyMeasurable.integral_prod_right'
  have hle (t : ℝ) : ∀ᵐ x ∂μ,
      Real.exp (t * ∫ y, F (x, y) ∂ν) ≤ ∫ y, Real.exp (t * F (x, y)) ∂ν := by
    filter_upwards [h.integrable.prod_right_ae, (h.integrable_exp_mul t).prod_right_ae]
      with x hx hx'
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun y => Set.mem_univ _) (hx.const_mul t) hx'
  have hi (t : ℝ) : Integrable (fun x => Real.exp (t * ∫ y, F (x, y) ∂ν)) μ :=
    (h.integrable_exp_mul t).integral_prod_left.mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hF.const_mul t))
      ((hle t).mono fun x hx => by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  refine ⟨hi, fun t => ?_⟩
  refine (integral_mono_ae (hi t) (h.integrable_exp_mul t).integral_prod_left (hle t)).trans ?_
  rw [← integral_prod _ (h.integrable_exp_mul t)]
  exact h.mgf_le t

end ProbabilityTheory
