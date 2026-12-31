/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Connected.Basic
import LeanMachineLearning.ForMathlib.Data.Finset.RelationEnumeration

/-!
# Finite closed covers of connected spaces

Let finitely many closed nonempty sets cover a preconnected space. Then they can be numbered so
that each of them, except the first, meets an earlier one. In other words, the graph of the
intersections has a spanning tree with a given root. For example, the points of a finite net of
radius `ε` in a connected metric space can be numbered so that each is at distance at most `2 ε`
from an earlier one.

## Main results

* `Finset.exists_nonempty_inter_of_iUnion_eq_univ`: a proper nonempty part of the family meets the
  rest.
* `Finset.exists_enumeration_of_iUnion_eq_univ`: the numbering.
-/

open Set

public section

namespace Finset

variable {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X] {s : Finset ι} {B : ι → Set X}

/-- If finitely many closed nonempty sets cover a preconnected space, then one of the sets of a
proper nonempty part of the family meets one of the others. -/
theorem exists_nonempty_inter_of_iUnion_eq_univ (hclosed : ∀ i ∈ s, IsClosed (B i))
    (hne : ∀ i ∈ s, (B i).Nonempty) (hcover : ⋃ i ∈ s, B i = Set.univ) {t : Finset ι} (hts : t ⊂ s)
    (ht : t.Nonempty) : ∃ i ∈ t, ∃ j ∈ s, j ∉ t ∧ (B j ∩ B i).Nonempty := by
  classical
  obtain ⟨j, hj, hjt⟩ := exists_of_ssubset hts
  obtain ⟨i, hi⟩ := ht
  have hclosed' (u : Finset ι) (hu : u ⊆ s) : IsClosed (⋃ i ∈ u, B i) :=
    u.finite_toSet.isClosed_biUnion fun i hi ↦ hclosed i (hu hi)
  have hmem (u : Finset ι) (hu : u ⊆ s) {i : ι} (hi : i ∈ u) :
      (Set.univ ∩ ⋃ i ∈ u, B i).Nonempty := by
    obtain ⟨x, hx⟩ := hne i (hu hi)
    exact ⟨x, Set.mem_univ x, mem_iUnion₂.2 ⟨i, hi, hx⟩⟩
  have hsub : (Set.univ : Set X) ⊆ (⋃ i ∈ t, B i) ∪ ⋃ i ∈ s \ t, B i := fun x _ ↦ by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hcover.ge (Set.mem_univ x))
    by_cases hit : i ∈ t
    · exact Or.inl (mem_iUnion₂.2 ⟨i, hit, hx⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, mem_sdiff.2 ⟨hi, hit⟩, hx⟩)
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _
    (hclosed' t hts.subset) (hclosed' (s \ t) sdiff_subset) hsub (hmem t hts.subset hi)
    (hmem (s \ t) sdiff_subset (mem_sdiff.2 ⟨hj, hjt⟩))
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx1
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx2
  exact ⟨i, hi, j, (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2, x, hxj, hxi⟩

/-- **Numbering a finite closed cover of a connected space**: if the closed nonempty sets `B i`,
`i ∈ s`, cover a preconnected space and `i₀ ∈ s`, then `s = {p 0, …, p (|s| - 1)}` with `p 0 = i₀`,
and each `B (p (k + 1))` meets a set `B (p (q k))` with `q k ≤ k`. -/
theorem exists_enumeration_of_iUnion_eq_univ (hclosed : ∀ i ∈ s, IsClosed (B i))
    (hne : ∀ i ∈ s, (B i).Nonempty) (hcover : ⋃ i ∈ s, B i = Set.univ) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∃ (p : ℕ → ι) (q : ℕ → ℕ), p 0 = i₀ ∧ (∀ i ∈ s, ∃ k < s.card, p k = i) ∧
      ∀ k, k + 1 < s.card → q k ≤ k ∧ (B (p (k + 1)) ∩ B (p (q k))).Nonempty :=
  exists_enumeration_of_forall_ssubset (r := fun j i ↦ (B j ∩ B i).Nonempty)
    (fun _ hts ht ↦ exists_nonempty_inter_of_iUnion_eq_univ hclosed hne hcover hts ht) hi₀

end Finset
