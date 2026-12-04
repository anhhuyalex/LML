/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-!
# `β exp (-β c)` is small for large `β`

* `Real.thirty_two_mul_mul_exp_neg_le_one`: if `0 < c` and `64 ≤ β c ^ 2` then
  `32 β exp (-(β c)) ≤ 1`.
-/

@[expose] public section

namespace Real

/-- If `0 < c` and `64 ≤ β c ^ 2`, then `32 β exp (-(β c)) ≤ 1`. -/
theorem thirty_two_mul_mul_exp_neg_le_one {β c : ℝ} (hc : 0 < c) (hβ : 64 ≤ β * c ^ 2) :
    32 * β * Real.exp (-(β * c)) ≤ 1 := by
  have hβ0 : 0 < β := by
    by_contra h
    nlinarith [sq_nonneg c, mul_nonneg (not_lt.1 h |> neg_nonneg.2) (sq_nonneg c)]
  have hx : 0 ≤ β * c := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [sq_nonneg (β * c)]

end Real
