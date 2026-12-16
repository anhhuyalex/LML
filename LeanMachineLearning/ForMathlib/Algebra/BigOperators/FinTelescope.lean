/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel

/-!
# Telescoping sums over the increments below a given index

The increments `f i.succ - f i.castSucc` of a function `f` on `Fin (r + 1)`, summed over the indices
`i < k`, have the sum `f k - f 0`. Mathlib has the version over `Finset.Iic` (`Fin.sum_Iic_sub`),
which does not contain the empty sum `k = 0`.
-/

public section

/-- **A telescoping sum**: the increments of `f` below `k` have the sum `f k - f 0`. -/
theorem Fin.sum_ite_lt_succ_sub_castSucc {M : Type*} [AddCommGroup M] {r : ℕ} (f : Fin (r + 1) → M)
    (k : Fin (r + 1)) :
    ∑ i : Fin r, (if i.val < k.val then f i.succ - f i.castSucc else 0) = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    have h (i : Fin r) : (if i.val < k.succ.val then f i.succ - f i.castSucc else 0) =
        (if i.val < k.castSucc.val then f i.succ - f i.castSucc else 0) +
          if i = k then f i.succ - f i.castSucc else 0 := by
      rcases lt_trichotomy i.val k.val with hi | hi | hi
      · simp [hi, hi.trans k.val.lt_succ_self, Fin.ext_iff, hi.ne]
      · obtain rfl := Fin.ext hi
        simp
      · simp [Fin.ext_iff, hi.ne', Nat.lt_succ_iff, hi.not_ge, hi.le.not_gt]
    simp only [h, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    abel

end
