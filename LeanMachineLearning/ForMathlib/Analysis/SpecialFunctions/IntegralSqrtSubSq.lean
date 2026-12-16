/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The area of a half disc

Mathlib has `integral_sqrt_one_sub_sq : ∫ x in (-1)..1, √(1 - x²) = π / 2`.  Rescaling gives the half
disc of any radius `r > 0`: `∫ x, √(r² - x²) = π r² / 2`, the integrand vanishing outside
`[-r, r]` because `√` of a negative number is `0`.

* `sqrt_sq_sub_sq_eq_zero_of_notMem`, `integrable_sqrt_sq_sub_sq`: support and integrability.
* `intervalIntegral_sqrt_sq_sub_sq`, `integral_sqrt_sq_sub_sq`: the area `π r² / 2`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real

/-- The half disc integrand `√(r² - x²)` vanishes outside `[-r, r]`. -/
theorem sqrt_sq_sub_sq_eq_zero_of_notMem {r x : ℝ} (hr : 0 ≤ r) (hx : x ∉ Icc (-r) r) :
    √(r ^ 2 - x ^ 2) = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h <;> nlinarith

theorem integrable_sqrt_sq_sub_sq {r : ℝ} (hr : 0 ≤ r) : Integrable fun x : ℝ => √(r ^ 2 - x ^ 2) :=
  (show Continuous fun x : ℝ => √(r ^ 2 - x ^ 2) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r))
      fun _ hx => sqrt_sq_sub_sq_eq_zero_of_notMem hr hx)

/-- The area of the half disc of radius `r > 0` as an interval integral. -/
theorem intervalIntegral_sqrt_sq_sub_sq {r : ℝ} (hr : 0 < r) :
    ∫ x in (-r)..r, √(r ^ 2 - x ^ 2) = π * r ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun y : ℝ => √(r ^ 2 - y ^ 2)) (c := r) hr.ne'
  have e : ∀ u : ℝ, √(r ^ 2 - (r * u) ^ 2) = r * √(1 - u ^ 2) := fun u => by
    rw [show r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  simp only [e, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, mul_neg,
    mul_one, smul_eq_mul] at h
  field_simp at h ⊢
  linarith

/-- The area of the half disc of radius `r > 0`: `∫ √(r² - x²) dx = π r² / 2`. -/
theorem integral_sqrt_sq_sub_sq {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, √(r ^ 2 - x ^ 2) = π * r ^ 2 / 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-r) r)
    (fun x hx => sqrt_sq_sub_sq_eq_zero_of_notMem hr.le hx), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral_sqrt_sq_sub_sq hr]
