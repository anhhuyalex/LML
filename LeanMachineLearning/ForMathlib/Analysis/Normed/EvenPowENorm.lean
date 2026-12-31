/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real

/-!
# Even powers of the extended norm of a real number

## Main results

* `Real.eNorm_pow_of_even`: `‖x‖ₑ ^ n = ENNReal.ofReal (x ^ n)` for even `n`.
-/

public section

/-- An even power of the extended norm of a real number is the power of the number. -/
theorem Real.eNorm_pow_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    ‖x‖ₑ ^ n = ENNReal.ofReal (x ^ n) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), hn.pow_abs]
