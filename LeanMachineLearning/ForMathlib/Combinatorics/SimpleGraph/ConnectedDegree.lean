/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The degree of a connected weighted graph

Give every edge of a connected graph a weight of at least one. A set of vertices has at most one
element more than the total weight, with equality exactly when the graph is a tree, all weights are
one and the set is everything.

## Main results

* `SimpleGraph.Connected.card_finset_le_sum_add_one`
* `SimpleGraph.Connected.card_finset_eq_sum_add_one_iff`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, end of the proof of Lemma A.3, where the
  set is the boundary of a monomial in the edge variables.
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
