/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Eventual statements from choices along ultrafilters

A statement for all points `y ∈ S i` that holds for all large `i` can be proved by contradiction:
choose bad points `y i ∈ S i` along an ultrafilter. If the points have to be good for all large `i`,
and not only along the ultrafilter, then the choice needs points of `S i` at the other indices.

* `Filter.eventually_forall_notMem_of_forall_ultrafilter`: the eventual statement from a
  contradiction for every choice of points and every finer ultrafilter.
-/

public section

namespace Filter

/-- Let the sets `S i` be nonempty for all large `i`. Suppose that there are no points `y i` such
that `y i ∈ S i` for all large `i` and `y i ∈ A i` along an ultrafilter finer than `l`. Then for all
large `i` no point of `S i` is in `A i`. -/
theorem eventually_forall_notMem_of_forall_ultrafilter {ι X : Type*} {l : Filter ι}
    {S A : ι → Set X} (hS : ∀ᶠ i in l, (S i).Nonempty)
    (h : ∀ U : Ultrafilter ι, ↑U ≤ l → ∀ y : ι → X, (∀ᶠ i in l, y i ∈ S i) →
      ¬∀ᶠ i in (U : Filter ι), y i ∈ A i) : ∀ᶠ i in l, ∀ y ∈ S i, y ∉ A i := by
  by_contra hcon
  have hex : ∀ᶠ i in l, ∃ y, y ∈ S i ∧ ((S i ∩ A i).Nonempty → y ∈ A i) := by
    filter_upwards [hS] with i hi
    by_cases hA : (S i ∩ A i).Nonempty
    · exact hA.imp fun y hy => ⟨hy.1, fun _ => hy.2⟩
    · exact hi.imp fun y hy => ⟨hy, fun h' => (hA h').elim⟩
  have : l.NeBot := ⟨fun h' => hcon (h' ▸ eventually_bot)⟩
  have : Nonempty X := hS.exists.choose_spec.to_type
  obtain ⟨y, hy⟩ := hex.choice
  have hne : (l ⊓ 𝓟 {i | (S i ∩ A i).Nonempty}).NeBot := frequently_iff_neBot.1 fun h' =>
    hcon (h'.mono fun i hi y hy hc => hi ⟨y, hy, hc⟩)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {i | (S i ∩ A i).Nonempty})
  refine h U (hU.trans inf_le_left) y (hy.mono fun i hi => hi.1) ?_
  filter_upwards [(hU.trans inf_le_left) hy, hU.trans inf_le_right (mem_principal_self _)]
    with i h1 h2 using h1.2 h2

end Filter
