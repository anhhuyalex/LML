/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The function `arcsin √x`

The function `x ↦ arcsin √x` maps `[0, 1]` onto `[0, π / 2]` and stabilizes the variance of a
Bernoulli variable: its derivative is `1 / (2 √(x (1 - x)))`.

## Main results

* `Real.hasDerivAt_arcsin_sqrt`: the derivative.
* `Real.sqrt_two_div_pi_mul_arcsin_sqrt_sub_le`: a difference of values at two points on different
  sides of `1 / 2` is at most of the order of their distance.
-/

public section

open Real (arcsin)

/-- The derivative of `arcsin √x` at a point of `(0, 1)`. -/
theorem Real.hasDerivAt_arcsin_sqrt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ arcsin √x) (1 / (2 * √(x * (1 - x)))) x := by
  have h1 := Real.hasDerivAt_sqrt hx.1.ne'
  have h2 : √x < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hx.2)
  have h3 := (Real.hasDerivAt_arcsin (by linarith [Real.sqrt_nonneg x]) h2.ne).comp x h1
  refine h3.congr_deriv ?_
  rw [Real.sq_sqrt hx.1.le, Real.sqrt_mul hx.1.le]
  field_simp

/-- For `x ≤ 1 / 2 ≤ y` in `[0, 1]` the difference of the values of `arcsin √·` is at most
`π / √2` times `y - x`. Near the endpoints of `[0, 1]` there is no such bound. -/
theorem Real.sqrt_two_div_pi_mul_arcsin_sqrt_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) : √2 / Real.pi * (arcsin √y - arcsin √x) ≤ y - x := by
  set a := arcsin √x
  set b := arcsin √y
  have hsin {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Real.sin (arcsin √r) ^ 2 = r := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg r]) (Real.sqrt_le_one.2 h1),
      Real.sq_sqrt h0]
  have hhalf : arcsin √(1 / 2) = Real.pi / 4 := by
    rw [Real.arcsin_eq_iff_eq_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      Real.sin_pi_div_four]
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ha : a ≤ Real.pi / 4 := hhalf ▸ Real.monotone_arcsin (Real.sqrt_le_sqrt hx)
  have hb : Real.pi / 4 ≤ b := hhalf ▸ Real.monotone_arcsin (Real.sqrt_le_sqrt hy)
  have ha0 : 0 ≤ a := Real.arcsin_nonneg.2 (Real.sqrt_nonneg _)
  have hb1 : b ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have h1 : y - x = Real.sin (b - a) * Real.sin (b + a) := by
    have hb2 : Real.sin b ^ 2 = y := hsin (by linarith) hy1
    have ha2 : Real.sin a ^ 2 = x := hsin hx0 (by linarith)
    rw [← hb2, ← ha2, Real.sin_sub, Real.sin_add]
    have h2 := Real.sin_sq_add_cos_sq a
    have h3 := Real.sin_sq_add_cos_sq b
    linear_combination Real.sin a ^ 2 * h3 - Real.sin b ^ 2 * h2
  have h2 : 2 / Real.pi * (b - a) ≤ Real.sin (b - a) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have h3 : √2 / 2 ≤ Real.sin (b + a) := by
    rw [← Real.sin_pi_div_four]
    rcases le_total (b + a) (Real.pi / 2) with h4 | h4
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h4 (by linarith)
    · rw [← Real.sin_pi_sub (b + a)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  rw [h1]
  calc √2 / Real.pi * (b - a) = 2 / Real.pi * (b - a) * (√2 / 2) := by ring
    _ ≤ _ := mul_le_mul h2 h3 (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
