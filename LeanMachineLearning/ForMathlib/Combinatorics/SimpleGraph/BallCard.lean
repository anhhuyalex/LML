/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# The size of a ball in a graph of bounded degree

In a graph in which every vertex has at most `d` neighbours, at most `∑_{i ≤ L} d ^ i` vertices
are within distance `L` of a given vertex.  The graph may be infinite.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **A ball in a graph of maximum degree `d`** contains at most `∑_{i ≤ L} d ^ i` vertices. -/
theorem encard_setOf_edist_le_le {d : ℕ} (hd : ∀ v, (G.neighborSet v).encard ≤ d) (c : V) (L : ℕ) :
    {v | G.edist c v ≤ L}.encard ≤ ∑ i ∈ range (L + 1), (d : ℕ∞) ^ i := by
  induction L generalizing c with
  | zero =>
    have : {v | G.edist c v ≤ (0 : ℕ)} = {c} := by
      ext v
      simp only [Set.mem_ofPred, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
        Set.mem_singleton_iff]
      exact eq_comm
    rw [this]
    simp
  | succ L ih =>
    have hN : (G.neighborSet c).Finite := Set.finite_of_encard_le_coe (hd c)
    -- a vertex other than `c` is within distance `L` of a neighbour of `c`
    have hsub : {v | G.edist c v ≤ (L + 1 : ℕ)} ⊆
        insert c (⋃ u ∈ G.neighborSet c, {v | G.edist u v ≤ L}) := by
      intro v hv
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (Set.mem_ofPred.1 hv))
      cases p with
      | nil => exact Set.mem_insert _ _
      | @cons _ u _ h q =>
        refine Set.mem_insert_of_mem _ (Set.mem_iUnion₂.2 ⟨u, h, ?_⟩)
        have : ((q.cons h).length : ℕ∞) ≤ (L + 1 : ℕ) := hp ▸ hv
        rw [Walk.length_cons, Nat.cast_le] at this
        exact (edist_le q).trans (by exact_mod_cast Nat.le_of_succ_le_succ this)
    have hunion : (⋃ u ∈ G.neighborSet c, {v | G.edist u v ≤ L}).encard ≤
        d * ∑ i ∈ range (L + 1), (d : ℕ∞) ^ i := by
      refine (hN.encard_biUnion_le _).trans ?_
      rw [finsum_mem_eq_finite_toFinset_sum _ hN]
      refine (sum_le_card_nsmul _ _ _ fun u _ => ih u).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      rw [← hN.encard_eq_coe_toFinset_card]
      exact hd c
    refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans
      ((add_le_add hunion le_rfl).trans_eq ?_))
    rw [geom_sum_succ (n := L + 1)]

/-- **Vertices within distance `L` of a set**: in a finite graph of maximum degree `d` there are at
most `|S| ∑_{i ≤ L} d ^ i` of them. -/
theorem card_filter_exists_edist_le_le [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (hd : ∀ v, G.degree v ≤ d) (S : Finset V) (L : ℕ)
    [DecidablePred fun v => ∃ w ∈ S, G.edist w v ≤ L] :
    #{v | ∃ w ∈ S, G.edist w v ≤ L} ≤ #S * ∑ i ∈ range (L + 1), d ^ i := by
  classical
  have hball (w : V) : #{v | G.edist w v ≤ L} ≤ ∑ i ∈ range (L + 1), d ^ i := by
    have hN (v : V) : (G.neighborSet v).encard ≤ d := by
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, card_neighborSet_eq_degree]
      exact_mod_cast hd v
    have h := G.encard_setOf_edist_le_le hN w L
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_ofPred] at h
    exact_mod_cast h
  refine (card_le_card (t := S.biUnion fun w => {v | G.edist w v ≤ L}) fun v hv => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun w _ => hball w)
  obtain ⟨w, hw, h⟩ := (mem_filter.1 hv).2
  exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ _, h⟩⟩

end SimpleGraph
