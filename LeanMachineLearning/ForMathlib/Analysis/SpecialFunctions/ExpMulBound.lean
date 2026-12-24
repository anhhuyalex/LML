/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Comparison of the bounds `K exp (r t)`

A function of exponential growth is bounded by `K exp (r t)`, where `t ≥ 0` is a norm of its
argument. These lemmas enlarge the constant `K`, the rate `r` and the norm `t`.

* `Real.mul_exp_mul_le_mul_exp_mul`: monotonicity in `K`, `r` and `t`.
* `Real.mul_exp_mul_le_abs_mul_exp_abs_mul`: the version with `|K|` and `|r|`, for constants of
  unknown sign.
* `Real.mul_exp_mul_le_exp_add_one_mul`: a factor `t` is absorbed by the rate `r + 1`.
-/

@[expose] public section

namespace Real

variable {K K' r r' t t' : ℝ}

/-- `K exp (r t) ≤ K' exp (r' t')` when `K ≤ K'`, `r ≤ r'` and `0 ≤ t ≤ t'`, with `K'` and `r'`
nonnegative. No sign is needed for `K` and `r`. -/
theorem mul_exp_mul_le_mul_exp_mul (hK : K ≤ K') (hK' : 0 ≤ K') (hr : r ≤ r') (hr' : 0 ≤ r')
    (ht : 0 ≤ t) (htt' : t ≤ t') : K * exp (r * t) ≤ K' * exp (r' * t') :=
  mul_le_mul hK (exp_le_exp.2 (mul_le_mul hr htt' ht hr')) (exp_pos _).le hK'

/-- `K exp (r t) ≤ |K| exp (|r| t')` for `0 ≤ t ≤ t'`. -/
theorem mul_exp_mul_le_abs_mul_exp_abs_mul (K r : ℝ) (ht : 0 ≤ t) (htt' : t ≤ t') :
    K * exp (r * t) ≤ |K| * exp (|r| * t') :=
  mul_exp_mul_le_mul_exp_mul (le_abs_self K) (abs_nonneg K) (le_abs_self r) (abs_nonneg r) ht htt'

/-- `t exp (r t) ≤ exp ((r + 1) t)`. -/
theorem mul_exp_mul_le_exp_add_one_mul (r t : ℝ) : t * exp (r * t) ≤ exp ((r + 1) * t) := by
  rw [add_mul, one_mul, add_comm, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp t]) (exp_pos _).le

end Real
