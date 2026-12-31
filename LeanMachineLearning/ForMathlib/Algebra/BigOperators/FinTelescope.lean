/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.Fin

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
  simpa only [Finset.sum_filter, Fin.lt_def, Fin.val_castSucc] using
    Fin.sum_filter_castSucc_lt_succ_sub_castSucc f k

end
