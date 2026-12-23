/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Monotone.Extension

/-!
# Monotone extensions with control of the values

A monotone function on a set with values in an interval has a monotone extension with values in the
same interval. A monotone function on a finite chain `ι` extends, along a strictly monotone map
`q : ι → α`, to a monotone step function on `α` that takes only the original values.
-/

@[expose] public section

open Finset

/-- **A monotone function on a set with values in `[a, b]` has a monotone extension with values in
`[a, b]`.** -/
theorem MonotoneOn.exists_monotone_extension_mem_Icc {α β : Type*} [PartialOrder α]
    [ConditionallyCompleteLinearOrder β] {f : α → β} {s : Set α} {a b : β} (hf : MonotoneOn f s)
    (hab : a ≤ b) (h : ∀ x ∈ s, f x ∈ Set.Icc a b) :
    ∃ g : α → β, Monotone g ∧ (∀ x, g x ∈ Set.Icc a b) ∧ Set.EqOn f g s := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_monotone_extension
    ⟨a, Set.forall_mem_image.2 fun x hx => (h x hx).1⟩
    ⟨b, Set.forall_mem_image.2 fun x hx => (h x hx).2⟩
  refine ⟨fun x => max a (min b (g x)), fun x y hxy => max_le_max le_rfl (min_le_min le_rfl
    (hg hxy)), fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, fun x hx => ?_⟩
  dsimp only
  rw [← hfg hx, min_eq_right (h x hx).2, max_eq_right (h x hx).1]

/-- **A monotone function on a finite chain extends along a strictly monotone map.** Let `q` embed
a finite linear order `ι` with a least element strictly monotonically into a preorder `α`, and let
`d : ι → β` be monotone. Then `d` factors through `q` as a monotone function on all of `α` whose
values are values of `d`: send `x` to `d` of the largest `k` with `q k ≤ x`, or of `⊥` if there is
none. -/
theorem StrictMono.exists_monotone_comp_eq {ι α β : Type*} [LinearOrder ι] [OrderBot ι]
    [Finite ι] [Preorder α] [Preorder β] {q : ι → α} (hq : StrictMono q) {d : ι → β}
    (hd : Monotone d) :
    ∃ φ : α → β, Monotone φ ∧ (∀ k, φ (q k) = d k) ∧ ∀ x, ∃ k, φ x = d k := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun x => d ((univ.filter fun k => q k ≤ x).sup id), fun x y hxy => hd ?_,
    fun k => congrArg d ?_, fun x => ⟨_, rfl⟩⟩
  · exact Finset.sup_mono (Finset.monotone_filter_right _ fun k _ hk => le_trans hk hxy)
  · refine le_antisymm (Finset.sup_le fun j hj => hq.le_iff_le.1 (mem_filter.1 hj).2) ?_
    exact Finset.le_sup (f := id) (mem_filter.2 ⟨mem_univ _, le_rfl⟩)
