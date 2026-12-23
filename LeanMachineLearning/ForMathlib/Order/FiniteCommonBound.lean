/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Common constants for finitely many statements

Let `Θ` be a finite type. If each statement `Q θ` holds for some constant, and remains true for
larger constants, then all of the statements hold for one common constant. In particular, finitely
many functions that are bounded above have a common upper bound.

## Main results

* `Finite.exists_ge_forall_of_monotone`: the common constant, which can be chosen above any given
  constant.
* `Finite.exists_ge_forall_forall_le`, `Finite.exists_forall_forall_le`: the common upper bound.
-/

@[expose] public section

variable {Θ α : Type*} [Finite Θ] [LinearOrder α]

/-- Finitely many statements that are monotone in a constant, and that hold for some constants, hold
for one common constant. The common constant can be chosen above any given constant `c`. -/
theorem Finite.exists_ge_forall_of_monotone {Q : Θ → α → Prop} (hQ : ∀ θ, Monotone (Q θ))
    (h : ∀ θ, ∃ C, Q θ C) (c : α) : ∃ C, c ≤ C ∧ ∀ θ, Q θ C := by
  choose C hC using h
  have : Nonempty α := ⟨c⟩
  obtain ⟨K, hK⟩ := Set.Finite.bddAbove (Set.finite_range C)
  exact ⟨max c K, le_max_left _ _, fun θ =>
    hQ θ ((hK ⟨θ, rfl⟩).trans (le_max_right _ _)) (hC θ)⟩

/-- Finitely many functions that are bounded above have a common upper bound. It can be chosen above
any given constant `c`. -/
theorem Finite.exists_ge_forall_forall_le {X : Type*} {g : Θ → X → α}
    (h : ∀ θ, ∃ C, ∀ x, g θ x ≤ C) (c : α) : ∃ C, c ≤ C ∧ ∀ θ x, g θ x ≤ C :=
  exists_ge_forall_of_monotone (Q := fun θ C => ∀ x, g θ x ≤ C)
    (fun _ _ _ hab hx x => (hx x).trans hab) h c

/-- Finitely many functions that are bounded above have a common upper bound. -/
theorem Finite.exists_forall_forall_le [Nonempty α] {X : Type*} {g : Θ → X → α}
    (h : ∀ θ, ∃ C, ∀ x, g θ x ≤ C) : ∃ C, ∀ θ x, g θ x ≤ C :=
  (exists_ge_forall_forall_le h (Classical.arbitrary α)).imp fun _ hC => hC.2
