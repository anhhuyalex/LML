/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean of a bounded function

If `‖f‖ ≤ C` almost everywhere for a probability measure, then the norm of the mean of `f` is at
most `C`. This is Mathlib's `norm_integral_le_of_norm_le_const` without the factor `μ.real univ`.
For a bound at every point see also `norm_integral_le_of_forall_norm_le`, which allows the zero
measure.

## Main results

* `MeasureTheory.norm_integral_le_of_ae_norm_le`
-/

public section

namespace MeasureTheory

/-- **A bound that holds almost everywhere is a bound of the mean** for a probability measure. No
measurability is needed. -/
theorem norm_integral_le_of_ae_norm_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E} {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

end MeasureTheory
