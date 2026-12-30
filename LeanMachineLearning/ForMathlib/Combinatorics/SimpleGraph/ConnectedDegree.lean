/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ZMod.Basic

/-!
# The degree of a connected weighted graph

Give every edge of a connected graph a weight of at least one. A set of vertices has at most one
element more than the total weight, with equality exactly when the graph is a tree, all weights are
one and the set is everything.

## Main results

* `SimpleGraph.Connected.card_finset_le_sum_add_one`
* `SimpleGraph.Connected.card_finset_eq_sum_add_one_iff`
* `Finsupp.hammingNorm_weight_boundary_le_degree_add_one`
* `Finsupp.eq_one_of_hammingNorm_weight_boundary_eq`: the equality case, spanning trees.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, end of the proof of Lemma A.3, where the set is
  the boundary of a monomial in the edge variables.
-/

public section

open Finset

namespace SimpleGraph.Connected

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet] {ν : H.edgeSet → ℕ}

private lemma card_le_and_card_edge_le (hH : H.Connected) (hν : ∀ e, 1 ≤ ν e) (B : Finset W) :
    #B ≤ Fintype.card W ∧ Fintype.card W ≤ Fintype.card H.edgeSet + 1 ∧
      Fintype.card H.edgeSet ≤ ∑ e, ν e := by
  refine ⟨B.card_le_univ, ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card] using hH.card_vert_le_card_edgeSet_add_one
  · simpa using sum_le_sum fun e (_ : e ∈ univ) ↦ hν e

/-- A set of vertices of a connected graph has at most one element more than the total weight of
the edges. -/
theorem card_finset_le_sum_add_one {W : Type*} [Finite W] {H : SimpleGraph W} [Fintype H.edgeSet]
    {ν : H.edgeSet → ℕ} (hH : H.Connected) (hν : ∀ e, 1 ≤ ν e) (B : Finset W) :
    #B ≤ ∑ e, ν e + 1 := by
  have := Fintype.ofFinite W
  have := card_le_and_card_edge_le hH hν B
  omega

/-- Equality in `card_finset_le_sum_add_one` holds exactly for a tree with unit weights and all
of its vertices. -/
theorem card_finset_eq_sum_add_one_iff (hH : H.Connected) (hν : ∀ e, 1 ≤ ν e) (B : Finset W) :
    #B = ∑ e, ν e + 1 ↔ H.IsTree ∧ (∀ e, ν e = 1) ∧ B = univ := by
  have h := card_le_and_card_edge_le hH hν B
  have htree : H.IsTree ↔ Fintype.card H.edgeSet + 1 = Fintype.card W := by
    rw [isTree_iff_connected_and_card]
    simp only [Nat.card_eq_fintype_card, hH, true_and]
  have hone : (∀ e, ν e = 1) ↔ ∑ e, ν e = Fintype.card H.edgeSet := by
    rw [Fintype.card_eq_sum_ones, eq_comm, sum_eq_sum_iff_of_le fun e _ ↦ hν e]
    simp [eq_comm]
  rw [htree, hone, ← card_eq_iff_eq_univ]
  omega

end SimpleGraph.Connected

namespace Finsupp

variable {V E : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The graph of an unsplittable set of bonds is connected on the vertices which its bonds touch. -/
private lemma connected_induce_of_unsplittable [Finite V] (a b : E → V) {F : Finset E} (hF :
      F.Nonempty)
    (hsplit : ∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) :
    ((SimpleGraph.fromEdgeSet ((fun e ↦ s(a e, b e)) '' ↑F)).induce
      ↑(F.image a ∪ F.image b)).Connected := by
  classical
  have := Fintype.ofFinite V
  set G := SimpleGraph.fromEdgeSet ((fun e ↦ s(a e, b e)) '' ↑F) with hG
  set T : Finset V := F.image a ∪ F.image b with hT
  have ha (e : E) (he : e ∈ F) : a e ∈ T := mem_union_left _ (mem_image_of_mem a he)
  have hb (e : E) (he : e ∈ F) : b e ∈ T := mem_union_right _ (mem_image_of_mem b he)
  have hadj (e : E) (he : e ∈ F) :
      (G.induce ↑T).Reachable ⟨a e, ha e he⟩ ⟨b e, hb e he⟩ := by
    by_cases h : a e = b e
    · simp only [h, SimpleGraph.Reachable.refl]
    · exact SimpleGraph.Adj.reachable ⟨⟨e, he, rfl⟩, h⟩
  obtain ⟨e₀, he₀⟩ := hF
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨a e₀, ha e₀ he₀⟩, ?_⟩
  set W : Finset V := {v | ∃ h : v ∈ T, (G.induce ↑T).Reachable ⟨a e₀, ha e₀ he₀⟩ ⟨v, h⟩} with hW
  have hmem (e : E) (he : e ∈ F) : a e ∈ W ↔ b e ∈ W := by
    simp only [hW, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hb e he, h.trans (hadj e he)⟩,
      fun ⟨_, h⟩ ↦ ⟨ha e he, h.trans (hadj e he).symm⟩⟩
  have hall : ∀ e ∈ F, a e ∈ W := (hsplit W hmem).resolve_right fun h ↦
    h e₀ he₀ (by simpa [hW] using ha e₀ he₀)
  rintro ⟨v, hv⟩
  have hvW : v ∈ W := by
    obtain h | h := mem_union.1 hv
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      exact hall e he
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      exact (hmem e he).1 (hall e he)
  exact (mem_filter.1 hvW).2.2

local notation "∂[" a ", " b "]" =>
  fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)

omit [Fintype V] in
/-- An unsplittable set of bonds touches at most one vertex more than it has bonds. -/
private lemma card_image_union_image_le [Finite V] (a b : E → V) {F : Finset E} (hF : F.Nonempty)
    (hsplit : ∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) :
    #(F.image a ∪ F.image b) ≤ #F + 1 := by
  classical
  have := Fintype.ofFinite V
  set T : Finset V := F.image a ∪ F.image b with hT
  have hconn := (connected_induce_of_unsplittable a b hF hsplit).card_vert_le_card_edgeSet_add_one
  have hedge : Nat.card ((SimpleGraph.fromEdgeSet
      ((fun e ↦ s(a e, b e)) '' ↑F)).induce ↑T).edgeSet ≤ #F := by
    refine (Nat.card_le_card_of_injective (β := (fun e ↦ s(a e, b e)) '' (F : Set E))
      (fun x ↦ ⟨x.val.map Subtype.val, ?_⟩) fun x y h ↦ ?_).trans ?_
    · obtain ⟨x, hx⟩ := x
      induction x using Sym2.ind
      exact ((SimpleGraph.fromEdgeSet_adj _).1 hx).left
    · exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.1 h))
    · rw [Nat.card_coe_set_eq]
      exact (Set.ncard_image_le F.finite_toSet).trans_eq (Set.ncard_coe_finset _)
  have hcard : Nat.card ((T : Set V) : Type _) = #T := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h := hconn.trans (Nat.add_le_add_right hedge 1)
  rwa [hcard] at h

/-- The vertices of odd degree are among those touched by the bonds. -/
private lemma filter_weight_boundary_subset (a b : E → V) (ν : E →₀ ℕ) :
    (univ.filter fun v ↦ Finsupp.weight ∂[a, b] ν v ≠ 0) ⊆
      ν.support.image a ∪ ν.support.image b := by
  intro v hv
  by_contra h
  refine (mem_filter.1 hv).2 ?_
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine sum_eq_zero fun e he ↦ ?_
  have h1 : v ≠ a e := fun h1 ↦ h (mem_union_left _ (h1 ▸ mem_image_of_mem a he))
  have h2 : v ≠ b e := fun h2 ↦ h (mem_union_right _ (h2 ▸ mem_image_of_mem b he))
  simp [h1, h2]

omit [Fintype V] [DecidableEq V] in
private lemma card_support_le_degree (ν : E →₀ ℕ) : #ν.support ≤ ν.degree := by
  rw [Finsupp.degree_apply, card_eq_sum_ones]
  exact Finset.sum_le_sum fun e he ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)

/-- **The boundary of an unsplittable monomial** (Li, Li, Qi and Sun, end of the proof of Lemma
A.3): if the bonds of `ν` cannot be split into two parts with no common vertex, at most
`ν.degree + 1` vertices have odd degree. -/
theorem hammingNorm_weight_boundary_le_degree_add_one (a b : E → V) (ν : E →₀ ℕ)
    (hsplit : ∀ W : Finset V, (∀ e ∈ ν.support, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ ν.support, a e ∈ W) ∨ ∀ e ∈ ν.support, a e ∉ W) :
    hammingNorm (Finsupp.weight ∂[a, b] ν) ≤ ν.degree + 1 := by
  classical
  obtain hF | hF := ν.support.eq_empty_or_nonempty
  · simp [Finsupp.support_eq_empty.1 hF]
  exact (card_le_card (filter_weight_boundary_subset a b ν)).trans
    ((card_image_union_image_le a b hF hsplit).trans
      (Nat.add_le_add_right (card_support_le_degree ν) 1))

/-- **Equality in the boundary bound**: an unsplittable monomial with `ν.degree + 1` vertices of
odd degree is squarefree, every vertex it touches has odd degree, and it touches one vertex more
than it has bonds, so it is a spanning tree of these vertices. -/
theorem eq_one_of_hammingNorm_weight_boundary_eq (a b : E → V) (ν : E →₀ ℕ)
    (hsplit : ∀ W : Finset V, (∀ e ∈ ν.support, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ ν.support, a e ∈ W) ∨ ∀ e ∈ ν.support, a e ∉ W)
    (h : hammingNorm (Finsupp.weight ∂[a, b] ν) = ν.degree + 1) :
    (∀ e ∈ ν.support, ν e = 1) ∧
      (univ.filter fun v ↦ Finsupp.weight ∂[a, b] ν v ≠ 0) =
        ν.support.image a ∪ ν.support.image b ∧
      #(ν.support.image a ∪ ν.support.image b) = #ν.support + 1 := by
  have hF : ν.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 ↦ by
    subst h0
    simp at h
  have h₁ := card_le_card (filter_weight_boundary_subset a b ν)
  have h₂ := card_image_union_image_le a b hF hsplit
  have h₃ := card_support_le_degree ν
  unfold hammingNorm at h
  refine ⟨fun e he ↦ ?_, eq_of_subset_of_card_le (filter_weight_boundary_subset a b ν) (by omega),
    by omega⟩
  have hsum : ∑ e ∈ ν.support, 1 = ∑ e ∈ ν.support, ν e := by
    rw [← card_eq_sum_ones, ← Finsupp.degree_apply]
    omega
  exact ((sum_eq_sum_iff_of_le fun e he ↦
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)).1 hsum e he).symm

end Finsupp
