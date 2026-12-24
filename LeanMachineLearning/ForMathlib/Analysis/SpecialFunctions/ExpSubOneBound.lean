/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# First and second order bounds for `exp t - 1`

These bounds hold for all real arguments. The bound `|exp a - exp b| ≤ exp M * |a - b|` for
`a, b ≤ M`, from which the first-order bounds follow, is `Real.abs_exp_sub_exp_le` of Tau Ceti.

* `Real.abs_exp_sub_exp_le_abs_sub_mul_add`: `|exp a - exp b| ≤ |a - b| * (exp a + exp b)`.
* `Real.abs_exp_sub_one_le_abs_mul_exp_abs`: `|exp t - 1| ≤ |t| * exp |t|`.
* `Real.abs_exp_sub_one_sub_le_sq_mul_exp_abs`: `|exp t - 1 - t| ≤ exp |t| / 2 * t ^ 2`.
* `Real.abs_exp_sub_one_le_abs_add_sq_mul_exp`: `|exp t - 1| ≤ |t| + exp |t| / 2 * t ^ 2`.
-/

public section

namespace Real

/-- `|e^a - e^b| ≤ |a - b| (e^a + e^b)`. -/
theorem abs_exp_sub_exp_le_abs_sub_mul_add (a b : ℝ) :
    |exp a - exp b| ≤ |a - b| * (exp a + exp b) := by
  refine (abs_exp_sub_exp_le (le_max_left a b) (le_max_right a b)).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases max_choice a b with h | h <;> rw [h]
  exacts [le_add_of_nonneg_right (exp_pos b).le, le_add_of_nonneg_left (exp_pos a).le]

/-- `|exp t - 1| ≤ |t| exp |t|`. -/
theorem abs_exp_sub_one_le_abs_mul_exp_abs (t : ℝ) : |exp t - 1| ≤ |t| * exp |t| := by
  simpa [mul_comm] using abs_exp_sub_exp_le (le_abs_self t) (abs_nonneg t)

/-- `|exp t - 1 - t| ≤ t² exp |t| / 2`. -/
theorem abs_exp_sub_one_sub_le_sq_mul_exp_abs (t : ℝ) :
    |exp t - 1 - t| ≤ exp |t| / 2 * t ^ 2 := by
  rw [abs_of_nonneg (by linarith [add_one_le_exp t])]
  linarith [exp_le_one_add_add_sq_div_two_mul_exp_abs t]

/-- The first-order bound of the exponential function, with an error of second order. -/
theorem abs_exp_sub_one_le_abs_add_sq_mul_exp (t : ℝ) :
    |exp t - 1| ≤ |t| + exp |t| / 2 * t ^ 2 := by
  have h := abs_add_le t (exp t - 1 - t)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (abs_exp_sub_one_sub_le_sq_mul_exp_abs t))

end Real
