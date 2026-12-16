/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The semicircle law

The density of the semicircle law (Wigner's law) is `x ↦ (2π)⁻¹ √(4 - x²)` on `[-2, 2]` and `0`
outside.  Since `Real.sqrt` of a negative number is `0`, the single formula
`(2π)⁻¹ √(4 - x²)` already vanishes for `|x| ≥ 2`, so no case distinction is needed and no
separate name is introduced for the density.

Krzakala--Zdeborová, Section 3.2.3 ("From Stieltjes to the spectrum").

* `integral_sqrt_four_sub_sq`: the area `2π` of the half disc of radius two.
* `integral_sqrt_four_sub_sq_div_two_pi`: the density integrates to one.
* `isProbabilityMeasure_withDensity_sqrt_four_sub_sq_div_two_pi`: the semicircle law is a
  probability measure.
-/

@[expose] public section

open MeasureTheory Set

namespace SpinGlasses

/-- The semicircle density vanishes outside `[-2, 2]`. -/
theorem sqrt_four_sub_sq_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Icc (-2 : ℝ) 2) :
    √(4 - x ^ 2) = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h <;> nlinarith

theorem integrable_sqrt_four_sub_sq : Integrable fun x : ℝ => √(4 - x ^ 2) :=
  (show Continuous fun x : ℝ => √(4 - x ^ 2) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      fun _ hx => sqrt_four_sub_sq_eq_zero_of_notMem hx)

/-- The area of the half disc of radius two. -/
theorem intervalIntegral_sqrt_four_sub_sq : ∫ x in (-2 : ℝ)..2, √(4 - x ^ 2) = 2 * Real.pi := by
  have h := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun y : ℝ => √(4 - y ^ 2)) (c := 2) two_ne_zero
  have e : ∀ u : ℝ, √(4 - (2 * u) ^ 2) = 2 * √(1 - u ^ 2) := fun u => by
    rw [show 4 - (2 * u) ^ 2 = 2 ^ 2 * (1 - u ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  simp only [e, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq] at h
  norm_num at h
  linarith

theorem integral_sqrt_four_sub_sq : ∫ x : ℝ, √(4 - x ^ 2) = 2 * Real.pi := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-2 : ℝ) 2)
    (fun x hx => sqrt_four_sub_sq_eq_zero_of_notMem hx), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral_sqrt_four_sub_sq]

/-- The semicircle density `(2π)⁻¹ √(4 - x²)` integrates to one. -/
theorem integral_sqrt_four_sub_sq_div_two_pi : ∫ x : ℝ, √(4 - x ^ 2) / (2 * Real.pi) = 1 := by
  rw [integral_div, integral_sqrt_four_sub_sq]
  field_simp

/-- The semicircle law `(2π)⁻¹ √(4 - x²) dx` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_sqrt_four_sub_sq_div_two_pi :
    IsProbabilityMeasure
      (volume.withDensity fun x : ℝ => ENNReal.ofReal (√(4 - x ^ 2) / (2 * Real.pi))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sqrt_four_sub_sq.div_const _)
      (Filter.Eventually.of_forall fun x => by positivity), integral_sqrt_four_sub_sq_div_two_pi]
  simp

end SpinGlasses
