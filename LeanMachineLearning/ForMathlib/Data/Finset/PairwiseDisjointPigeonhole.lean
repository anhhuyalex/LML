/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.CompleteLattice.Finset

/-!
# A pigeonhole principle for pairwise disjoint finite sets

* `Finset.exists_disjoint_of_card_inter_biUnion_lt`: if pairwise disjoint sets `S v`, `v ∈ V`,
  meet `J` in fewer than `|V|` points, one of them misses `J`.
* `Finset.pairwiseDisjoint_pair_of_ne`, `Finset.exists_pair_disjoint_of_card_lt`: the same for
  two-element sets `{(pairMap v).1, (pairMap v).2}` with distinct cross-coordinates.
* `Finset.card_inter_biUnion_union_pairs_lt`: adding `m` pairs to `J` adds at most `2m` points.
* `Finset.sum_card_le_card_of_pairwiseDisjoint`: pairwise disjoint subsets of a finite type have
  at most as many elements in all as the type.

First written for the vanishing lemmas of Hanen's theorem (Talagrand, Lemmas 1.11.4–1.11.5,
`SpinGlasses/Talagrand/Hanen/SKHanenVanishing.lean`).
-/

@[expose] public section

open scoped BigOperators

namespace Finset

/-- Pairwise disjoint subsets of a finite type have at most as many elements in all as the type. -/
theorem sum_card_le_card_of_pairwiseDisjoint {ι α : Type*} [Fintype α] {s : Finset ι}
    {S : ι → Finset α} (hS : (s : Set ι).PairwiseDisjoint S) :
    ∑ i ∈ s, (S i).card ≤ Fintype.card α :=
  card_disjiUnion s S hS ▸ card_le_univ _

/-- **Combinatorial pigeonhole principle for pairwise disjoint sets.**
If a collection of pairwise disjoint sets `S v` for `v ∈ V` has an intersection with `J` of
cardinality strictly less than `V.card`, then at least one set `S v` is disjoint from `J`. -/
theorem exists_disjoint_of_card_inter_biUnion_lt {α β : Type*} [DecidableEq β]
    (V : Finset α) (S : α → Finset β) (J : Finset β)
    (hdisj : (V : Set α).PairwiseDisjoint S)
    (hcard : (V.biUnion S ∩ J).card < V.card) :
    ∃ v ∈ V, Disjoint (S v) J := by
  by_contra! h
  have hne' : ∀ v ∈ V, (S v ∩ J).Nonempty := by
    intro v hv
    rw [← Finset.not_disjoint_iff_nonempty_inter]
    exact h v hv
  have hle : ∀ v ∈ V, 1 ≤ (S v ∩ J).card := fun v hv =>
    Finset.Nonempty.card_pos (hne' v hv)
  have hsum : V.card ≤ ∑ v ∈ V, (S v ∩ J).card := by
    rw [card_eq_sum_ones]
    exact Finset.sum_le_sum fun v hv => hle v hv
  have hdisj' : (V : Set α).PairwiseDisjoint (fun v => S v ∩ J) := by
    intro u hu w hw huw
    exact (hdisj hu hw huw).mono inter_subset_left inter_subset_left
  have hcard_eq : (V.biUnion (fun v => S v ∩ J)).card = ∑ v ∈ V, (S v ∩ J).card :=
    Finset.card_biUnion hdisj'
  rw [Finset.biUnion_inter, hcard_eq] at hcard
  omega

/-- Pairs whose four cross-coordinates differ give pairwise disjoint two-element sets. -/
theorem pairwiseDisjoint_pair_of_ne {α β : Type*} [DecidableEq β] (V : Finset α)
    (pairMap : α → β × β)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) :
    (V : Set α).PairwiseDisjoint (fun v => ({(pairMap v).1, (pairMap v).2} : Finset β)) := by
  intro u hu w hw huw
  dsimp only [Function.onFun]
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy
  simp only [mem_insert, mem_singleton] at hx hy
  obtain ⟨h1, h2, h3, h4⟩ := hdisj u hu w hw huw
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Specialized pigeonhole principle for replica pairs: if `V* ∩ J` has cardinality strictly
less than `V.card`, there exists `v ∈ V` whose pair `pairMap v = (p₁, p₂)` has both elements
outside `J`. -/
theorem exists_pair_disjoint_of_card_lt {α β : Type*} [DecidableEq β]
    (V : Finset α) (pairMap : α → β × β) (J : Finset β)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (hcard : (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card < V.card) :
    ∃ v ∈ V, (pairMap v).1 ∉ J ∧ (pairMap v).2 ∉ J := by
  obtain ⟨v, hv, hdisj_v⟩ := exists_disjoint_of_card_inter_biUnion_lt V
    (fun v => {(pairMap v).1, (pairMap v).2}) J (pairwiseDisjoint_pair_of_ne V pairMap hdisj)
    hcard
  obtain ⟨h1, h2⟩ := Finset.disjoint_insert_left.mp hdisj_v
  exact ⟨v, hv, h1, Finset.disjoint_singleton_left.mp h2⟩

/-- Cardinality bound for derivative index sets: adding `m` pairs of replica indices to `J`
increases the intersection with `V*` by at most `2 * m`. If `2 * m + r < card V` and
`card (V* ∩ J) ≤ r`, then the union still intersects `V*` strictly less than `card V`. -/
theorem card_inter_biUnion_union_pairs_lt {α β : Type*} [DecidableEq β]
    (V : Finset α) (S : α → Finset β) (J : Finset β)
    {m r : ℕ} (p : Fin m → β × β)
    (hcard : (V.biUnion S ∩ J).card ≤ r)
    (hr : 2 * m + r < V.card) :
    (V.biUnion S ∩ (J ∪ Finset.univ.biUnion (fun j => {(p j).1, (p j).2}))).card < V.card := by
  let Jpairs : Finset β := Finset.univ.biUnion (fun j => {(p j).1, (p j).2})
  have h_inter : V.biUnion S ∩ (J ∪ Jpairs) = (V.biUnion S ∩ J) ∪ (V.biUnion S ∩ Jpairs) :=
    Finset.inter_union_distrib_left (V.biUnion S) J Jpairs
  rw [h_inter]
  have h_le := card_union_le (V.biUnion S ∩ J) (V.biUnion S ∩ Jpairs)
  have h_sub : (V.biUnion S ∩ Jpairs).card ≤ Jpairs.card := card_le_card inter_subset_right
  have h_pairs : Jpairs.card ≤ 2 * m := by
    simpa [Jpairs, mul_comm] using
      Finset.card_biUnion_le_card_mul (univ : Finset (Fin m))
        (fun j => {(p j).1, (p j).2}) 2 (fun _ _ => card_insert_le _ _)
  omega

/-- A function which does not depend on the replicas of the pairs of `V` keeps this property when
the replicas are renamed by an injection `ι`. -/
theorem apply_update_comp_eq_of_mem_biUnion_pairs {R S κ α γ : Type*} [DecidableEq R]
    [DecidableEq S] {ι : R → S} (hι : Function.Injective ι) (V : Finset κ) (pairMap : κ → R × R)
    (f : (R → α) → γ)
    (hf : ∀ (ε : R → α) (i : R) (t : α),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      f (Function.update ε i t) = f ε) (ε : S → α) (i : S) (t : α)
    (hi : i ∈ V.biUnion (fun v => {ι (pairMap v).1, ι (pairMap v).2})) :
    f (fun r => Function.update ε i t (ι r)) = f (fun r => ε (ι r)) := by
  simp only [mem_biUnion, mem_insert, mem_singleton] at hi
  obtain ⟨v, hv, rfl | rfl⟩ := hi
  · exact (congrArg f (Function.update_comp_eq_of_injective ε hι _ t)).trans
      (hf _ _ t (mem_biUnion.2 ⟨v, hv, by simp⟩))
  · exact (congrArg f (Function.update_comp_eq_of_injective ε hι _ t)).trans
      (hf _ _ t (mem_biUnion.2 ⟨v, hv, by simp⟩))

/-- Renaming the replicas by an embedding does not change how many replicas the pairs of `V` have in
common with `J`. -/
theorem card_biUnion_pairs_inter_map {R S κ : Type*} [DecidableEq R] [DecidableEq S]
    (ι : R ↪ S) (V : Finset κ) (pairMap : κ → R × R) (J : Finset R) :
    (V.biUnion (fun v => {ι (pairMap v).1, ι (pairMap v).2}) ∩ J.map ι).card =
      (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card := by
  have h : V.biUnion (fun v => {ι (pairMap v).1, ι (pairMap v).2}) =
      (V.biUnion fun v => {(pairMap v).1, (pairMap v).2}).map ι := by
    simp only [map_eq_image, biUnion_image, image_insert, image_singleton]
  rw [h, ← map_inter, card_map]

end Finset
