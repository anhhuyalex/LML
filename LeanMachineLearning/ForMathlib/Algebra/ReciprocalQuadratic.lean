/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The reciprocal quadratic `q² + b q + 1`

`q² + b q + 1 = 0` is equivalent to `1/q + q + b = 0`; its real roots are `(-b ± √(b² - 4)) / 2`,
which exist iff `|b| ≥ 2`, and the two roots are reciprocal.

* `sq_add_mul_add_one_eq_zero_iff`
* `sq_add_mul_add_one_ne_zero`
-/

@[expose] public section

/-- The roots `q = (-λ ± √(λ² - 4)) / 2` of the self-consistency equation, real iff
`|λ| ≥ 2` (Section 3.2.2). -/
theorem sq_add_mul_add_one_eq_zero_iff {lam : ℝ} (hlam : 4 ≤ lam ^ 2) (q : ℝ) :
    q ^ 2 + lam * q + 1 = 0 ↔
      q = (-lam + √(lam ^ 2 - 4)) / 2 ∨ q = (-lam - √(lam ^ 2 - 4)) / 2 := by
  have hs : √(lam ^ 2 - 4) * √(lam ^ 2 - 4) = lam ^ 2 - 4 :=
    Real.mul_self_sqrt (by linarith)
  have := quadratic_eq_zero_iff (one_ne_zero (α := ℝ)) (c := 1) (b := lam)
    (by rw [discrim]; linarith [hs]) q
  simpa [sq, mul_assoc] using this

theorem sq_add_mul_add_one_ne_zero {lam : ℝ} (hlam : lam ^ 2 < 4) (q : ℝ) :
    q ^ 2 + lam * q + 1 ≠ 0 := by
  nlinarith [sq_nonneg (q + lam / 2)]
