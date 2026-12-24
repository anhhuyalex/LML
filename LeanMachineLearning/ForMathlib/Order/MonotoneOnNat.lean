/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.SuccPred.Nat

/-!
# Monotone finite sequences

* `monotoneOn_nat_Iic_of_le_succ`: if `f n ≤ f (n + 1)` for all `n < k`, then `f` is monotone on
  `{0, …, k}`. Mathlib has the version for the numbers `n ≥ k`, `monotoneOn_nat_Ici_of_le_succ`.
-/

public section

/-- A finite sequence `f 0, …, f k` in a preorder is monotone if every term is at most the next
one. -/
theorem monotoneOn_nat_Iic_of_le_succ {α : Type*} [Preorder α] {f : ℕ → α} {k : ℕ}
    (hf : ∀ n < k, f n ≤ f (n + 1)) : MonotoneOn f (Set.Iic k) :=
  monotoneOn_of_le_add_one Set.ordConnected_Iic fun n _ _ hn => hf n hn
