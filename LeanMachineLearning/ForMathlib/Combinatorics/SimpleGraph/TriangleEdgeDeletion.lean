/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Count
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Finset.Sym

/-!
# Triangles, common neighbours and the deletion of one edge

Delete one edge `e` from a finite graph. The number of triangles decreases by the number of the
triangles that contain `e`, which is at most the number of common neighbours of its ends. Summed
over all edges, these numbers are three times the number of triangles.

The largest number of common neighbours of two different vertices, `SimpleGraph.maxCodegree`,
decreases by at most `1`. If it decreases and is attained at `u` and `v`, then `e` joins `u` or `v`
to a common neighbour, so this happens for at most `2 maxCodegree` edges.

These are the bounds for the changes under resampling of one edge, which are needed for the
concentration of the number of triangles in a random graph.

## Main results

* `SimpleGraph.sum_sub_card_cliqueFinset_deleteEdges`: the sum over the edges of the decrease of the
  number of cliques with `r` vertices is `C(r, 2)` times the number of these cliques.
* `SimpleGraph.sum_sub_triangleCount_deleteEdges`: the sum over the edges of the decrease of the
  number of triangles is three times the number of triangles.
* `SimpleGraph.triangleCount_sub_deleteEdges_le`: every decrease is at most the largest codegree.
* `SimpleGraph.sum_sq_maxCodegree_sub_deleteEdges_le`: the sum over the edges of the squared
  decrease of the largest codegree is at most `2 maxCodegree`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- The largest number of common neighbours of two different vertices. -/
noncomputable def maxCodegree (G : SimpleGraph V) : ℕ :=
  ⨆ q : {q : V × V // q.1 ≠ q.2}, (G.commonNeighbors q.val.1 q.val.2).ncard

theorem maxCodegree_def (G : SimpleGraph V) :
    G.maxCodegree = ⨆ q : {q : V × V // q.1 ≠ q.2}, (G.commonNeighbors q.val.1 q.val.2).ncard :=
  (rfl)

section Finite

variable [Finite V]

theorem ncard_commonNeighbors_le_maxCodegree (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    (G.commonNeighbors u v).ncard ≤ G.maxCodegree := by
  rw [maxCodegree_def]
  exact le_ciSup (f := fun q : {q : V × V // q.1 ≠ q.2} ↦
    (G.commonNeighbors q.val.1 q.val.2).ncard) (Set.finite_range _).bddAbove ⟨(u, v), h⟩

/-- The largest codegree increases with the graph. -/
theorem maxCodegree_mono : Monotone (maxCodegree : SimpleGraph V → ℕ) := by
  intro G H hGH
  rw [maxCodegree_def, maxCodegree_def]
  refine ciSup_mono (Set.finite_range _).bddAbove fun q ↦ Set.ncard_le_ncard ?_ (Set.toFinite _)
  exact fun w hw ↦ ⟨hGH hw.1, hGH hw.2⟩

/-- The largest codegree is attained, unless the graph has at most one vertex. -/
private theorem exists_ncard_commonNeighbors_eq_maxCodegree (G : SimpleGraph V)
    (h : G.maxCodegree ≠ 0) :
    ∃ u v, u ≠ v ∧ (G.commonNeighbors u v).ncard = G.maxCodegree := by
  rw [maxCodegree_def] at h ⊢
  rcases isEmpty_or_nonempty {q : V × V // q.1 ≠ q.2} with h0 | h0
  · exact absurd (by rw [iSup_of_empty']; exact sSup_empty) h
  · obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite
      (f := fun q : {q : V × V // q.1 ≠ q.2} ↦ (G.commonNeighbors q.val.1 q.val.2).ncard)
    exact ⟨q.val.1, q.val.2, q.property, hq⟩

end Finite

variable [Fintype V]

/-- The deletion of an edge destroys the cliques that contain it. -/
theorem card_cliqueFinset_deleteEdges_add [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) {e : Sym2 V} (he : ¬e.IsDiag) :
    #((G.deleteEdges {e}).cliqueFinset r) + #{t ∈ G.cliqueFinset r | e ∈ t.sym2} =
      #(G.cliqueFinset r) := by
  rw [← card_filter_add_card_filter_not (s := G.cliqueFinset r) fun t ↦ e ∈ t.sym2, add_comm]
  congr 2
  ext t
  simp only [mem_filter, mem_cliqueFinset_iff, isNClique_iff,
    isClique_iff_filter_sym2_subset_edgeSet, edgeSet_deleteEdges]
  refine ⟨fun h ↦ ⟨⟨fun f hf ↦ (h.1 hf).1, h.2⟩, fun het ↦ ?_⟩,
    fun h ↦ ⟨fun f hf ↦ ⟨h.1.1 hf, fun hfe ↦ h.2 ?_⟩, h.1.2⟩⟩
  · exact (h.1 (mem_coe.2 (mem_filter.2 ⟨het, he⟩))).2 rfl
  · rw [← Set.mem_singleton_iff.1 hfe]
    exact (mem_filter.1 hf).1

/-- **The cliques at the edges**: summed over all pairs of vertices, the number of cliques with `r`
vertices that are lost if the pair is not an edge any more is `C(r, 2)` times the number of these
cliques. -/
theorem sum_sub_card_cliqueFinset_deleteEdges [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    ∑ e : Sym2 V, (#(G.cliqueFinset r) - #((G.deleteEdges {e}).cliqueFinset r)) =
      r.choose 2 * #(G.cliqueFinset r) := by
  have h0 (e : Sym2 V) (he : e ∉ G.edgeFinset) :
      #(G.cliqueFinset r) - #((G.deleteEdges {e}).cliqueFinset r) = 0 := by
    refine Nat.sub_eq_zero_of_le (card_le_card fun t ↦ ?_)
    simp only [mem_cliqueFinset_iff]
    rw [deleteEdges_eq_self.2 (by simpa using he)]
    exact id
  have h (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      #(G.cliqueFinset r) - #((G.deleteEdges {e}).cliqueFinset r) =
        #{t ∈ G.cliqueFinset r | e ∈ t.sym2} := by
    rw [← card_cliqueFinset_deleteEdges_add G r (G.not_isDiag_of_mem_edgeFinset he),
      Nat.add_sub_cancel_left]
  rw [← sum_subset (subset_univ G.edgeFinset) fun e _ he ↦ h0 e he, sum_congr rfl h]
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := G.edgeFinset) (t := G.cliqueFinset r) fun e t ↦ e ∈ t.sym2
  simp only [bipartiteAbove, bipartiteBelow] at h2
  rw [h2, sum_const_nat (m := r.choose 2) fun t ht ↦ ?_, mul_comm]
  obtain ⟨hc, h3⟩ := (isNClique_iff _).1 (mem_cliqueFinset_iff.1 ht)
  rw [isClique_iff_filter_sym2_subset_edgeSet] at hc
  have h4 : {e ∈ G.edgeFinset | e ∈ t.sym2} = {e ∈ t.sym2 | ¬e.IsDiag} := by
    ext e
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.2, G.not_isDiag_of_mem_edgeFinset h.1⟩,
      fun h ↦ ⟨mem_edgeFinset.2 (hc (by simpa using h)), h.1⟩⟩
  rw [h4, card_sym2_filter_not_isDiag, h3]

/-- **The triangles at the edges**: summed over all pairs of vertices, the number of triangles that
are lost if the pair is not an edge any more is three times the number of triangles. -/
theorem sum_sub_triangleCount_deleteEdges (G : SimpleGraph V) :
    ∑ e : Sym2 V, (G.triangleCount - (G.deleteEdges {e}).triangleCount) =
      3 * G.triangleCount := by
  classical
  simp only [triangleCount_eq_card_cliqueFinset]
  exact G.sum_sub_card_cliqueFinset_deleteEdges 3

/-- The deletion of an edge destroys at most `maxCodegree` triangles. -/
theorem triangleCount_sub_deleteEdges_le (G : SimpleGraph V) {e : Sym2 V} (he : ¬e.IsDiag) :
    G.triangleCount - (G.deleteEdges {e}).triangleCount ≤ G.maxCodegree := by
  classical
  induction e with | _ u v
  have huv : u ≠ v := by simpa using he
  have h1 := G.card_cliqueFinset_deleteEdges_add 3 he
  rw [triangleCount_eq_card_cliqueFinset, triangleCount_eq_card_cliqueFinset]
  have h2 : #{t ∈ G.cliqueFinset 3 | s(u, v) ∈ t.sym2} ≤ (G.commonNeighbors u v).ncard := by
    rw [Set.ncard_eq_toFinset_card' (G.commonNeighbors u v)]
    refine card_le_card_of_surjOn (fun w ↦ {u, v, w}) fun t ht ↦ ?_
    obtain ⟨ht, hmem⟩ := mem_filter.1 ht
    obtain ⟨hc, h3⟩ := (isNClique_iff _).1 (mem_cliqueFinset_iff.1 ht)
    rw [mk_mem_sym2_iff] at hmem
    obtain ⟨w, hw⟩ := card_eq_one.1 (show #(t \ {u, v}) = 1 by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff, hmem]), h3, card_pair huv])
    have hw' : w ∈ t \ {u, v} := hw ▸ mem_singleton_self w
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hw'
    refine ⟨w, ?_, ?_⟩
    · simpa [mem_commonNeighbors] using
        ⟨hc hmem.1 hw'.1 (Ne.symm hw'.2.1), hc hmem.2 hw'.1 (Ne.symm hw'.2.2)⟩
    · have h5 := sdiff_union_of_subset (show {u, v} ⊆ t by simp [insert_subset_iff, hmem])
      rw [hw, singleton_union] at h5
      rw [← h5]
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
  have h6 := h2.trans (G.ncard_commonNeighbors_le_maxCodegree huv)
  omega

/-- The number of triangles increases with the graph. -/
theorem triangleCount_mono : Monotone (triangleCount : SimpleGraph V → ℕ) := by
  classical
  intro G H hGH
  simp only [triangleCount_eq_card_cliqueFinset]
  exact card_le_card (cliqueFinset_mono _ hGH)

/-- **The largest codegree changes for few edges.** The sum over the pairs of vertices of the
squared decrease of the largest codegree, if the pair is not an edge any more, is at most twice the
largest codegree. -/
theorem sum_sq_maxCodegree_sub_deleteEdges_le (G : SimpleGraph V) :
    ∑ e : Sym2 V, (G.maxCodegree - (G.deleteEdges {e}).maxCodegree) ^ 2 ≤
      2 * G.maxCodegree := by
  classical
  rcases eq_or_ne G.maxCodegree 0 with h0 | h0
  · simp [h0]
  obtain ⟨u, v, huv, hmax⟩ := G.exists_ncard_commonNeighbors_eq_maxCodegree h0
  set N := (G.commonNeighbors u v).toFinset with hN
  -- Only the edges from `u` or `v` to a common neighbour matter.
  set E := N.image (fun w ↦ s(u, w)) ∪ N.image fun w ↦ s(v, w) with hE
  have hE2 : #E ≤ 2 * G.maxCodegree := by
    rw [← hmax, Set.ncard_eq_toFinset_card', two_mul]
    exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
  have hle (e : Sym2 V) : (G.maxCodegree - (G.deleteEdges {e}).maxCodegree) ^ 2 ≤
      if e ∈ E then 1 else 0 := by
    have h2 := (G.deleteEdges {e}).ncard_commonNeighbors_le_maxCodegree huv
    split_ifs with he
    · obtain ⟨w₀, he⟩ : ∃ w₀, e = s(u, w₀) ∨ e = s(v, w₀) := by
        rcases mem_union.1 he with h | h <;> obtain ⟨w₀, -, rfl⟩ := mem_image.1 h
        · exact ⟨w₀, .inl rfl⟩
        · exact ⟨w₀, .inr rfl⟩
      have h3 : G.commonNeighbors u v \ {w₀} ⊆ (G.deleteEdges {e}).commonNeighbors u v := by
        rintro w ⟨⟨h4, h5⟩, hw⟩
        have hu : w ≠ u := h4.ne'
        have hv : w ≠ v := h5.ne'
        refine ⟨deleteEdges_adj.2 ⟨h4, ?_⟩, deleteEdges_adj.2 ⟨h5, ?_⟩⟩ <;>
          rcases he with rfl | rfl <;>
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hw ⊢ <;> tauto
      have h4 := Set.pred_ncard_le_ncard_sdiff_singleton (G.commonNeighbors u v) w₀
      have h5 := h4.trans ((Set.ncard_le_ncard h3 (Set.toFinite _)).trans h2)
      exact pow_le_one₀ zero_le (by omega)
    · have h3 : (G.deleteEdges {e}).commonNeighbors u v = G.commonNeighbors u v := by
        ext w
        simp only [mem_commonNeighbors, deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ?_⟩
        have hw : w ∈ N := by simpa [hN, mem_commonNeighbors] using h
        refine ⟨⟨h.1, fun hh ↦ he ?_⟩, ⟨h.2, fun hh ↦ he ?_⟩⟩
        · exact mem_union_left _ (mem_image.2 ⟨w, hw, hh⟩)
        · exact mem_union_right _ (mem_image.2 ⟨w, hw, hh⟩)
      rw [h3, hmax] at h2
      rw [Nat.sub_eq_zero_of_le h2, zero_pow two_ne_zero]
  refine (sum_le_sum fun e _ ↦ hle e).trans ?_
  rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one]
  exact (card_le_card inter_subset_right).trans hE2

end SimpleGraph
