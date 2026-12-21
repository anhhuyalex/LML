/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Powers of `25` against exponentials

The net of the unit ball has at most `5 ^ d` points and the midpoint trick squares this, so powers
`25 ^ M` appear in the union bounds.

* `Real.twentyFive_le_exp_four`: `25 ≤ exp 4`.
* `Real.twentyFive_pow_le_exp`: `25 ^ M ≤ exp (4 * M)`.
-/

@[expose] public section

namespace Real

/-- `25 ≤ exp 4`. -/
theorem twentyFive_le_exp_four : (25 : ℝ) ≤ Real.exp 4 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [this]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 4]

/-- `25 ^ M ≤ exp (4 M)`. -/
theorem twentyFive_pow_le_exp (M : ℕ) : (25 : ℝ) ^ M ≤ Real.exp (4 * M) :=
  calc (25 : ℝ) ^ M ≤ Real.exp 4 ^ M := pow_le_pow_left₀ (by norm_num) twentyFive_le_exp_four M
    _ = Real.exp (4 * M) := by rw [← Real.exp_natCast_mul]; ring_nf

end Real
