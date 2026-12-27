/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Powerset

/-!
# Counting the subsets with a given trace

The subsets of `s` with `n` elements whose intersection with a set `t` is a given set `a` are the
sets `a ∪ b`, where `b` has `n - #a` elements of `s \ t`. Tau Ceti has the count of the subsets
for which only the number of elements of the intersection is given, as
`Finset.card_filter_powersetCard_card_inter`.

## Main results

* `Finset.card_filter_powersetCard_inter_eq`: the number of these subsets.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The number of `n`-element subsets of `s` whose intersection with `t` is `a`. -/
theorem card_filter_powersetCard_inter_eq {s t a : Finset α} {n : ℕ} (ha : a ⊆ s ∩ t)
    (hn : #a ≤ n) : #{u ∈ s.powersetCard n | u ∩ t = a} = (#(s \ t)).choose (n - #a) := by
  have has : a ⊆ s := ha.trans inter_subset_left
  have hat : a ⊆ t := ha.trans inter_subset_right
  rw [← card_powersetCard]
  refine card_nbij' (· \ t) (a ∪ ·) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu', hut⟩ := mem_filter.1 hu
    obtain ⟨hus, hun⟩ := mem_powersetCard.1 hu'
    refine mem_powersetCard.2 ⟨sdiff_subset_sdiff hus Subset.rfl, ?_⟩
    rw [card_sdiff, inter_comm, hun, hut]
  · intro b hb
    obtain ⟨hbs, hbn⟩ := mem_powersetCard.1 hb
    have hbt : Disjoint b t := disjoint_of_subset_left hbs sdiff_disjoint
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset has (hbs.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint (hbt.symm.mono_left hat), hbn, Nat.add_sub_of_le hn]
    · rw [union_inter_distrib_right, inter_eq_left.2 hat, disjoint_iff_inter_eq_empty.1 hbt,
        union_empty]
  · intro u hu
    rw [← (mem_filter.1 hu).2]
    exact sup_inf_sdiff u t
  · intro b hb
    have hbt : Disjoint b t :=
      disjoint_of_subset_left (mem_powersetCard.1 hb).1 sdiff_disjoint
    change (a ∪ b) \ t = b
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hat, empty_union,
      sdiff_eq_self_of_disjoint hbt]

end Finset
