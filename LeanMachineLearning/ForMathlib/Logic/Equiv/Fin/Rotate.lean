/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The rotation of `Fin n` has no short periods
-/

@[expose] public section

/-- The rotation `i ↦ i + 1 (mod n)` of `Fin n` has no point of period `0 < m < n`. -/
theorem iterate_finRotate_apply_ne {n m : ℕ} (hm0 : m ≠ 0) (hm : m < n) (i : Fin n) :
    (finRotate n)^[m] i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  rw [← finCycle_eq_finRotate_iterate (k := ⟨m, hm⟩), finCycle_apply, Ne, add_eq_left,
    Fin.ext_iff]
  exact hm0
