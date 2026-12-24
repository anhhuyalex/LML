/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Abel

/-!
# Telescoping along the elements of a finite set

Adding the elements of a finite linearly ordered set one at a time, in increasing order, a
function of the subsets telescopes:
`∑ j ∈ s, (g {x ∈ s | x < j} - g {x ∈ s | x ≤ j}) = g ∅ - g s`
(`Finset.sum_filter_lt_sub_filter_le`). This is the decomposition used for products of commuting
involutions, for instance in Talagrand's (6.31)–(6.32).
-/

@[expose] public section

namespace Finset

/-- The elements of `s` that are at most `a ∈ s` are `a` and the elements of `s` below `a`. -/
theorem filter_le_eq_insert_filter_lt_of_mem {α : Type*} [LinearOrder α] [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∈ s) : {x ∈ s | x ≤ a} = insert a {x ∈ s | x < a} := by
  ext x
  simp only [mem_filter, mem_insert, le_iff_eq_or_lt]
  constructor
  · rintro ⟨hx, rfl | h⟩
    exacts [Or.inl rfl, Or.inr ⟨hx, h⟩]
  · rintro (rfl | ⟨hx, h⟩)
    exacts [⟨ha, Or.inl rfl⟩, ⟨hx, Or.inr h⟩]

/-- **Telescoping along a finite linearly ordered set**: the increments of `g` obtained by adding
the elements of `s` one at a time in increasing order sum to `g ∅ - g s`. -/
theorem sum_filter_lt_sub_filter_le {α M : Type*} [LinearOrder α] [AddCommGroup M]
    (g : Finset α → M) (s : Finset α) :
    ∑ j ∈ s, (g {x ∈ s | x < j} - g {x ∈ s | x ≤ j}) = g ∅ - g s := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert has]
    have hlt : {x ∈ insert a s | x < a} = s := by
      ext x; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_left hx.ne, fun h => ⟨Or.inr h, ha x h⟩⟩
    have hle : {x ∈ insert a s | x ≤ a} = insert a s := by
      ext x; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h.elim le_of_eq fun hx => (ha x hx).le⟩⟩
    have hfilt : ∀ j ∈ s, ∀ q : α → Prop, [DecidablePred q] → (∀ x, q x → x ≤ j) →
        {x ∈ insert a s | q x} = {x ∈ s | q x} := fun j hj q _ hq => by
      rw [filter_insert]
      split_ifs with h
      exacts [absurd ((hq a h).trans_lt (ha j hj)) (lt_irrefl a), rfl]
    rw [hlt, hle, sum_congr rfl fun j hj => by
      rw [hfilt j hj (· < j) fun x hx => hx.le, hfilt j hj (· ≤ j) fun x hx => hx], ih]
    abel

end Finset
