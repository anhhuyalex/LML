/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.IntegralSqrtSubSq
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The semicircle law

The density of the semicircle law (Wigner's law) is `x ↦ (2π)⁻¹ √(4 - x²)` on `[-2, 2]` and `0`
outside.  Since `Real.sqrt` of a negative number is `0`, the single formula
`(2π)⁻¹ √(4 - x²)` already vanishes for `|x| ≥ 2`, so no case distinction is needed and no
separate name is introduced for the density.

Krzakala--Zdeborová, Section 3.2.3 ("From Stieltjes to the spectrum").

* `integral_sqrt_four_sub_sq`: the area `2π` of the half disc of radius two (the case `r = 2` of
  `integral_sqrt_sq_sub_sq`).
* `integral_sqrt_four_sub_sq_div_two_pi`: the density integrates to one.
* `isProbabilityMeasure_withDensity_sqrt_four_sub_sq_div_two_pi`: the semicircle law is a
  probability measure.
-/

@[expose] public section

open MeasureTheory Set

namespace SpinGlasses

/-- The half disc of radius two has area `2π`: the case `r = 2` of `integral_sqrt_sq_sub_sq`. -/
theorem integral_sqrt_four_sub_sq : ∫ x : ℝ, √(4 - x ^ 2) = 2 * Real.pi := by
  have h := integral_sqrt_sq_sub_sq (r := 2) two_pos
  norm_num at h
  linarith

/-- The semicircle density `(2π)⁻¹ √(4 - x²)` integrates to one. -/
theorem integral_sqrt_four_sub_sq_div_two_pi : ∫ x : ℝ, √(4 - x ^ 2) / (2 * Real.pi) = 1 := by
  rw [integral_div, integral_sqrt_four_sub_sq]
  field_simp

/-- The semicircle law `(2π)⁻¹ √(4 - x²) dx` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_sqrt_four_sub_sq_div_two_pi :
    IsProbabilityMeasure
      (volume.withDensity fun x : ℝ => ENNReal.ofReal (√(4 - x ^ 2) / (2 * Real.pi))) := by
  have hint : Integrable fun x : ℝ => √(4 - x ^ 2) := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      integrable_sqrt_sq_sub_sq (r := 2) (by norm_num)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun x => by positivity), integral_sqrt_four_sub_sq_div_two_pi]
  simp

end SpinGlasses
