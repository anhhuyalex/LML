/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# A square-root bound for the binary entropy

The binary entropy `h p = - p log p - (1 - p) log (1 - p)` is at most `2 √(p (1 - p))`, for every
real number `p`. Near `p = 0` and `p = 1` this is much better than the bound `log 2`. For the
magnetization `s = 2 p - 1` it says that the entropy per spin is at most `√(1 - s ^ 2)`.

The proof uses `log y ≤ y - 1` for `y = 1 / √p`, which gives `- p log p ≤ 2 (√p - p)`.

## Main results

* `Real.negMulLog_le_two_mul_sqrt_sub`: `- x log x ≤ 2 (√x - x)` for `0 ≤ x`.
* `Real.binEntropy_le_two_mul_sqrt`: `h p ≤ 2 √(p (1 - p))`.
* `Real.binEntropy_one_add_div_two_le_sqrt`: `h ((1 + s) / 2) ≤ √(1 - s ^ 2)`.
-/

public section

namespace Real

/-- The function `- x log x` is at most `2 (√x - x)` for `0 ≤ x`. -/
theorem negMulLog_le_two_mul_sqrt_sub {x : ℝ} (hx : 0 ≤ x) : negMulLog x ≤ 2 * (√x - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h1 := log_le_sub_one_of_pos (inv_pos.2 (sqrt_pos.2 hx))
  rw [log_inv, log_sqrt hx.le] at h1
  have h2 : x * (√x)⁻¹ = √x := by rw [← div_eq_mul_inv, div_sqrt]
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [negMulLog]
  linarith

/-- The entropy of a sign with the mean `t`. -/
theorem binEntropy_one_add_div_two (t : ℝ) : binEntropy ((1 + t) / 2) =
    log 2 - ((1 + t) * log (1 + t) + (1 - t) * log (1 - t)) / 2 := by
  have h (x : ℝ) : negMulLog (x / 2) = x / 2 * log 2 - x * log x / 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [negMulLog, log_div hx two_ne_zero]
      ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - (1 + t) / 2 = (1 - t) / 2 by ring,
    h, h]
  ring

/-- **The binary entropy is at most twice the standard deviation** `√(p (1 - p))` of a Bernoulli
variable. No condition on `p` is needed: outside `[0, 1]` the binary entropy is not positive. -/
theorem binEntropy_le_two_mul_sqrt (p : ℝ) : binEntropy p ≤ 2 * √(p * (1 - p)) := by
  rcases le_total p 0 with h0 | h0
  · exact (binEntropy_nonpos_of_nonpos h0).trans (by positivity)
  rcases le_total 1 p with h1 | h1
  · exact (binEntropy_nonpos_of_one_le h1).trans (by positivity)
  have hq : 0 ≤ 1 - p := sub_nonneg.2 h1
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, sqrt_mul h0]
  have h2 := negMulLog_le_two_mul_sqrt_sub h0
  have h3 := negMulLog_le_two_mul_sqrt_sub hq
  have h4 : √p + √(1 - p) ≤ 1 + √p * √(1 - p) := by
    nlinarith [mul_nonneg (sub_nonneg.2 (sqrt_le_one.2 h1))
      (sub_nonneg.2 (sqrt_le_one.2 (sub_le_self 1 h0)))]
  linarith

/-- The binary entropy of a spin with the mean `s` is at most `√(1 - s ^ 2)`. -/
theorem binEntropy_one_add_div_two_le_sqrt (s : ℝ) : binEntropy ((1 + s) / 2) ≤ √(1 - s ^ 2) := by
  refine (binEntropy_le_two_mul_sqrt _).trans_eq ?_
  rw [show (1 + s) / 2 * (1 - (1 + s) / 2) = (1 - s ^ 2) / 2 ^ 2 by ring,
    sqrt_div' _ (by positivity), sqrt_sq zero_le_two]
  ring

end Real
