/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The rate function `K exp (-x / K)`

Exponentially small probabilities are often stated with one constant, as `K exp (-x / K)`. These
lemmas say that the constant can be increased and that the bound is trivial for `x ≤ K` when
`e ≤ K`.

## Main results

* `Real.mul_exp_neg_div_le_mul_exp_neg_div`: `K exp (-x / K)` increases with `K`.
* `Real.one_le_mul_exp_neg_div`: `1 ≤ K exp (-x / K)` for `e ≤ K` and `x ≤ K`.
-/

public section

namespace Real

/-- For `0 ≤ x`, the bound `K exp (-x / K)` increases with `K > 0`. -/
theorem mul_exp_neg_div_le_mul_exp_neg_div {x K L : ℝ} (hK : 0 < K) (hKL : K ≤ L) (hx : 0 ≤ x) :
    K * exp (-x / K) ≤ L * exp (-x / L) := by
  refine mul_le_mul hKL (exp_le_exp.2 ?_) (exp_pos _).le (hK.le.trans hKL)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hx hK hKL

/-- The bound `K exp (-x / K)` is at least one for `e ≤ K` and `x ≤ K`. -/
theorem one_le_mul_exp_neg_div {x K : ℝ} (hK : exp 1 ≤ K) (hx : x ≤ K) :
    1 ≤ K * exp (-x / K) := by
  have hK0 : 0 < K := (exp_pos 1).trans_le hK
  have h1 : -1 ≤ -x / K := by
    rw [neg_div, neg_le_neg_iff]
    exact (div_le_one hK0).2 hx
  calc (1 : ℝ) = exp 1 * exp (-1) := by rw [← exp_add]; simp
    _ ≤ K * exp (-x / K) := mul_le_mul hK (exp_le_exp.2 h1) (exp_pos _).le hK0.le

end Real
