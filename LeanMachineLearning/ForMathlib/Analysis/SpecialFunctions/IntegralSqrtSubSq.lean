/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The area of a half disc

Mathlib has `integral_sqrt_one_sub_sq : ∫ x in (-1)..1, √(1 - x²) = π / 2`.  The substitution
`t = r cos θ` handles any integrand against `√(r² - t²)`; in particular the half disc of radius `r`
has area `∫ x, √(r² - x²) = π r² / 2`, the integrand vanishing outside `[-r, r]` because `√` of a
negative number is `0`.

* `sqrt_sq_sub_sq_eq_zero_of_notMem`, `integrable_sqrt_sq_sub_sq`: support and integrability.
* `integral_sqrt_sq_sub_sq_smul`: the substitution `t = r cos θ`.
* `integral_sqrt_sq_sub_sq`, `intervalIntegral_sqrt_sq_sub_sq`: the area `π r² / 2`.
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

/-- **The substitution `t = r cos θ`** for integrals against `√(r² - t²)`, for every real `r`. -/
theorem integral_sqrt_sq_sub_sq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ)
    (f : ℝ → E) :
    ∫ t : ℝ, √(r ^ 2 - t ^ 2) • f t =
      ∫ θ in (0 : ℝ)..π, (r * Real.sin θ) ^ 2 • f (r * Real.cos θ) := by
  -- both sides are even in `r`
  wlog hr : 0 ≤ r generalizing r with H
  · have h := H (-r) (by linarith)
    rw [neg_sq] at h
    have hrefl := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun θ => (r * Real.sin θ) ^ 2 • f (r * Real.cos θ)) π
    simp only [Real.sin_pi_sub, Real.cos_pi_sub, mul_neg, sub_self, sub_zero] at hrefl
    simpa only [neg_mul, neg_sq, hrefl] using h
  rcases hr.eq_or_lt with rfl | hr
  · have h : ∀ t : ℝ, √(0 ^ 2 - t ^ 2) = 0 := fun t =>
      Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg t])
    simp only [h, zero_smul]
    simp
  have himg : (fun θ => r * Real.cos θ) '' Icc 0 π = Icc (-r) r := by
    rw [show (fun θ => r * Real.cos θ) = (fun c => r * c) ∘ Real.cos from rfl, image_comp,
      Real.bijOn_cos.image_eq, image_mul_left_Icc hr.le (by norm_num), mul_neg, mul_one]
  have h := integral_image_eq_integral_abs_deriv_smul (s := Icc 0 π)
    (f := fun θ => r * Real.cos θ) (f' := fun θ => r * -Real.sin θ) measurableSet_Icc
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul r).hasDerivWithinAt)
    (fun a ha b hb hab => Real.injOn_cos ha hb (mul_left_cancel₀ hr.ne' hab))
    (fun t => √(r ^ 2 - t ^ 2) • f t)
  have hsupp : ∀ t, t ∉ Icc (-r) r → √(r ^ 2 - t ^ 2) • f t = 0 := fun t ht => by
    rw [sqrt_sq_sub_sq_eq_zero_of_notMem hr.le ht, zero_smul]
  rw [himg, setIntegral_eq_integral_of_forall_compl_eq_zero hsupp] at h
  rw [h, intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsqrt : √(r ^ 2 - (r * Real.cos θ) ^ 2) = r * Real.sin θ := by
    rw [show r ^ 2 - (r * Real.cos θ) ^ 2 = (r * Real.sin θ) ^ 2 by
      rw [mul_pow, mul_pow, Real.sin_sq]
      ring, Real.sqrt_sq (mul_nonneg hr.le hsin)]
  rw [hsqrt, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hr.le hsin), smul_smul, sq]

/-- The area of the half disc of radius `r`: `∫ √(r² - x²) dx = π r² / 2`. -/
theorem integral_sqrt_sq_sub_sq (r : ℝ) : ∫ x : ℝ, √(r ^ 2 - x ^ 2) = π * r ^ 2 / 2 := by
  have h := integral_sqrt_sq_sub_sq_smul r fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one, mul_pow] at h
  rw [h, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp
  ring

/-- The area of the half disc of radius `r ≥ 0` as an interval integral. -/
theorem intervalIntegral_sqrt_sq_sub_sq {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in (-r)..r, √(r ^ 2 - x ^ 2) = π * r ^ 2 / 2 := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => sqrt_sq_sub_sq_eq_zero_of_notMem hr hx), integral_sqrt_sq_sub_sq]
