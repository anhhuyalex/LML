/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# An exponential dominates a linear function

The function `b x - K exp (c x)` tends to `-∞`, for `c, K > 0` and every real `b`. It is used for
bounds of the form (exponentially many events) times (a doubly exponentially small probability).

## Main results

* `Real.tendsto_mul_sub_mul_exp_atBot`.

## References

* W. Rudin, *Principles of Mathematical Analysis*, Theorem 8.6.
-/

public section

open Filter Real

namespace Real

/-- An exponential of `x` outweighs every multiple of `x`. -/
theorem tendsto_mul_sub_mul_exp_atBot (b : ℝ) {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    Tendsto (fun x => b * x - K * exp (c * x)) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have h2 : Tendsto (fun x => -(K / 2 * exp (c * x))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_exp_atTop.comp h1).const_mul_atTop (half_pos hK))
  have h3 := (isLittleO_pow_exp_atTop (n := 1)).def (show 0 < K / 2 / (|b| / c + 1) by positivity)
  refine tendsto_atBot_mono' atTop ?_ h2
  filter_upwards [h1.eventually h3, eventually_ge_atTop 0] with x hx hx0
  simp only [pow_one, norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le hx0), abs_exp] at hx
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hx
  have h4 : c * x * (|b| / c + 1) = |b| * x + c * x := by field_simp
  rw [h4] at hx
  linarith [mul_le_mul_of_nonneg_right (le_abs_self b) hx0, mul_nonneg hc.le hx0]

end Real
