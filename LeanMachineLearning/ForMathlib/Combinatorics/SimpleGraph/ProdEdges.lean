/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Products over ordered pairs of neighbours

The product over all vertices `i` and neighbours `k` of `i` is the product over the edges of the
contributions of both orientations (the multiplicative handshake lemma with weights).
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V M : Type*} [Fintype V] [CommMonoid M] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- `∏ i, ∏ k ∈ N i, f i k` is the product over the edges `ik` of `f i k * f k i`. -/
@[to_additive /-- `∑ i, ∑ k ∈ N i, f i k` is the sum over the edges `ik` of `f i k + f k i`. -/]
theorem prod_prod_neighborFinset_eq_prod_edgeFinset (f : V → V → M) :
    ∏ i, ∏ k ∈ G.neighborFinset i, f i k =
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i k => f i k * f k i, fun _ _ => mul_comm _ _⟩ e := by
  classical
  have h : ∏ i, ∏ k ∈ G.neighborFinset i, f i k = ∏ d : G.Dart, f d.fst d.snd := by
    rw [← prod_fiberwise_of_maps_to (g := fun d : G.Dart => d.fst) (t := univ) (by simp)]
    refine prod_congr rfl fun i _ => ?_
    rw [G.dart_fst_fiber i,
      prod_image fun a _ b _ h => G.dartOfNeighborSet_injective i h,
      prod_subtype (G.neighborFinset i) (p := fun k => k ∈ G.neighborSet i) (by simp)]
    rfl
  rw [h, ← prod_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
    (fun d _ => mem_edgeFinset.2 d.edge_mem)]
  refine prod_congr rfl fun e he => ?_
  induction e with
  | _ a b =>
    let d : G.Dart := ⟨(a, b), G.mem_edgeSet.1 (mem_edgeFinset.1 he)⟩
    have hd : ({d' : G.Dart | d'.edge = s(a, b)} : Finset _) = {d, d.symm} := d.edge_fiber
    rw [hd, prod_pair d.symm_ne.symm]
    rfl

/-- On a `d`-regular finite graph, `2 * |E| = |V| * d`. -/
theorem IsRegularOfDegree.two_mul_card_edgeFinset {d : ℕ} (hG : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = Fintype.card V * d := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl fun i _ => hG i, sum_const, card_univ, smul_eq_mul] at h
  exact h.symm

end SimpleGraph
