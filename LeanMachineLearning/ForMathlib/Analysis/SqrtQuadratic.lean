/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A quadratic inequality with a square-root term

If `x ≤ c₀/m + (K/√m) √x + a x` with `a ≤ 1/2`, then `x ≤ 4 (c₀ + K²)/m`.  This is the step that
turns an error of order `m^{-1/2}` multiplying `√x` into the rate `m^{-1}` for `x` itself (the
overlap variance `ν((R₁₂ - q)²)` in Talagrand, *Spin Glasses* Vol. I, (5.84)--(5.85)).
-/

@[expose] public section

/-- **The quadratic inequality `x ≤ c₀/m + (K/√m) √x + a x ⇒ x ≤ 4 (c₀ + K²)/m`** for `a ≤ 1/2`. -/
theorem quad_le_of_sqrt_error {x c₀ K a m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (ha : a ≤ 1 / 2)
    (h : x ≤ c₀ / m + K / √m * √x + a * x) :
    x ≤ 4 * (c₀ + K ^ 2) / m := by
  have hsm : 0 < √m := Real.sqrt_pos.2 hm
  have hsq : √m ^ 2 = m := Real.sq_sqrt hm.le
  have hx2 : √x ^ 2 = x := Real.sq_sqrt hx
  have key : K / √m * √x ≤ x / 4 + K ^ 2 / m := by
    have h1 : 0 ≤ (√x / 2 - K / √m) ^ 2 := sq_nonneg _
    have h2 : (K / √m) ^ 2 = K ^ 2 / m := by rw [div_pow, hsq]
    nlinarith [h1, h2, hx2]
  have h3 : x / 4 ≤ (c₀ + K ^ 2) / m := by
    have : (c₀ + K ^ 2) / m = c₀ / m + K ^ 2 / m := add_div _ _ _
    nlinarith [mul_le_mul_of_nonneg_right ha hx]
  have : x ≤ 4 * ((c₀ + K ^ 2) / m) := by linarith
  calc x ≤ 4 * ((c₀ + K ^ 2) / m) := this
    _ = 4 * (c₀ + K ^ 2) / m := by ring
