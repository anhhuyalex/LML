/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Choose

/-!
# The binomial coefficient is at most `(e n / j) ^ j`

The bound `n.choose j ≤ (exp 1 * n / j) ^ j` is `Nat.choose_le_exp_one_mul_div_pow` of Tau Ceti.

* `Nat.cast_choose_le_exp_of_exp_one_mul_div_le`: if moreover `e n / j ≤ exp l` and `j l ≤ A`, then
  `n.choose j ≤ exp A`.
-/

@[expose] public section

namespace Nat

/-- If `e n / j ≤ exp l` and `j l ≤ A`, then `n.choose j ≤ exp A` (no condition `0 < j`: for
`j = 0` the hypothesis `j l ≤ A` gives `0 ≤ A`). -/
theorem cast_choose_le_exp_of_exp_one_mul_div_le (n : ℕ) {j : ℕ} {l A : ℝ}
    (h : Real.exp 1 * n / j ≤ Real.exp l) (hjl : (j : ℝ) * l ≤ A) :
    (n.choose j : ℝ) ≤ Real.exp A :=
  calc (n.choose j : ℝ) ≤ (Real.exp 1 * n / j) ^ j := choose_le_exp_one_mul_div_pow n j
    _ ≤ Real.exp l ^ j := pow_le_pow_left₀ (by positivity) h j
    _ = Real.exp (j * l) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp A := Real.exp_le_exp.2 hjl

end Nat
