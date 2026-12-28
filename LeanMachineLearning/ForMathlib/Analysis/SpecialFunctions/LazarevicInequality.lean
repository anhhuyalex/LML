/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lazarević's inequality

For `x ≥ 0` this file proves `x ^ 3 * cosh x ≤ sinh x ^ 3`, in other words
`(cosh x) ^ (1 / 3) ≤ sinh x / x`. The function `sinh x / (cosh x) ^ (1 / 3) - x` is `0` at `0`.
With `a = (cosh x) ^ (1 / 3)` its derivative is `(a ^ 2 - 1) ^ 2 (2 a ^ 2 + 1) / (3 a ^ 4) ≥ 0`.

## Main results

* `Real.pow_three_mul_cosh_le_sinh_pow_three`: the inequality.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Springer, 1970, for the inequality of Lazarević.
-/

public section

namespace Real

/-- The derivative of `sinh x / (cosh x) ^ (1 / 3)` is at least `1`. -/
private theorem exists_hasDerivAt_sinh_mul_rpow_cosh (x : ℝ) :
    ∃ d, 1 ≤ d ∧ HasDerivAt (fun x => sinh x * cosh x ^ (-(1 / 3) : ℝ)) d x := by
  have hc := cosh_pos x
  refine ⟨_, ?_, (hasDerivAt_sinh x).fun_mul
    ((hasDerivAt_cosh x).rpow_const (p := -(1 / 3)) (.inl hc.ne'))⟩
  obtain ⟨a, ha, hac⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 3 = cosh x := ⟨cosh x ^ (1 / 3 : ℝ), by positivity, by
    rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num⟩
  have h1 : cosh x ^ (-(1 / 3) : ℝ) = a⁻¹ := by
    rw [← hac, ← rpow_natCast, ← rpow_mul ha.le, ← rpow_neg_one]; norm_num
  have h2 : cosh x ^ (-(1 / 3) - 1 : ℝ) = (a ^ 4)⁻¹ := by
    rw [rpow_sub_one hc.ne', h1, ← hac]; field_simp
  have hs : sinh x * sinh x = a ^ 6 - 1 := by
    linear_combination sinh_sq x - (cosh x + a ^ 3) * hac
  rw [h1, h2, ← hac]
  have e : a ^ 3 * a⁻¹ + sinh x * (sinh x * -(1 / 3) * (a ^ 4)⁻¹) - 1 =
      (a ^ 2 - 1) ^ 2 * (2 * a ^ 2 + 1) / (3 * a ^ 4) := by
    field_simp
    linear_combination -hs
  linarith [show 0 ≤ (a ^ 2 - 1) ^ 2 * (2 * a ^ 2 + 1) / (3 * a ^ 4) by positivity]

/-- **Lazarević's inequality:** `x ^ 3 * cosh x ≤ sinh x ^ 3` for `x ≥ 0`. -/
theorem pow_three_mul_cosh_le_sinh_pow_three {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  have hm : Monotone fun x => sinh x * cosh x ^ (-(1 / 3) : ℝ) - x := by
    have hd (x : ℝ) : ∃ d, 0 ≤ d ∧
        HasDerivAt (fun x => sinh x * cosh x ^ (-(1 / 3) : ℝ) - x) d x := by
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_sinh_mul_rpow_cosh x
      exact ⟨d - 1, sub_nonneg.2 hd, h.sub (hasDerivAt_id x)⟩
    refine monotone_of_deriv_nonneg (fun x => ?_) fun x => ?_
    · obtain ⟨d, -, h⟩ := hd x
      exact h.differentiableAt
    · obtain ⟨d, hd, h⟩ := hd x
      rwa [h.deriv]
  have h : x ≤ sinh x * cosh x ^ (-(1 / 3) : ℝ) := by
    have h := hm hx
    simp only [sinh_zero, zero_mul, sub_zero] at h
    linarith
  have hc := cosh_pos x
  have e : (cosh x ^ (-(1 / 3) : ℝ)) ^ 3 = (cosh x)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hc.le, ← rpow_neg_one]; norm_num
  calc x ^ 3 * cosh x ≤ (sinh x * cosh x ^ (-(1 / 3) : ℝ)) ^ 3 * cosh x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 3) hc.le
    _ = sinh x ^ 3 := by rw [mul_pow, e, inv_mul_cancel_right₀ hc.ne']

end Real
