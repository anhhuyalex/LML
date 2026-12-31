/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-free polydiscs of the independence polynomial

For a graph `G` with a weight `z v` on every vertex, the independence polynomial of a finite set
`Λ` of vertices is `Z Λ = ∑ ∏ v ∈ S, z v`, over the independent sets `S ⊆ Λ`. It is the partition
function of a gas of polymers with hard-core interaction. Dobrushin's criterion says that if
`‖z v‖ ≤ r v * ∏ u ∼ v, (1 - r u)` with `0 ≤ r u < 1`, then `Z Λ ≠ 0` for every `Λ`, and removing
one vertex `v` changes `Z Λ` by a relative amount at most `r v`. No finiteness of the graph is
needed, only of the neighbourhoods.

## Main results

* `SimpleGraph.sum_prod_isIndepSet_eq_add`: deletion of a vertex.
* `SimpleGraph.norm_sum_prod_isIndepSet_sub_le`: Dobrushin's criterion, with the ratio bound.
* `SimpleGraph.sum_prod_isIndepSet_ne_zero`: the partition function has no zeros.
* `SimpleGraph.prod_one_sub_le_norm_sum_prod_isIndepSet`, and the matching upper bound
  `SimpleGraph.norm_sum_prod_isIndepSet_le_prod_one_add`.

## References

* R. L. Dobrushin, *Estimates of semi-invariants for the Ising model at low temperatures*, in:
  Topics in statistical and theoretical physics, AMS Transl. 177 (1996), 59–81.
* A. D. Scott, A. D. Sokal, *The repulsive lattice gas, the independent-set polynomial, and the
  Lovász local lemma*, J. Stat. Phys. 118 (2005), arXiv:cond-mat/0309352. The criterion is their
  Theorem 5.1, here for hard-core interactions.
-/

public section

open Finset

namespace SimpleGraph

variable {V R : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The independence polynomial of the vertices `Λ` at the weights `z`. -/
local notation "Ξ[" z ", " Λ "]" =>
  ∑ S ∈ Finset.powerset Λ with SimpleGraph.IsIndepSet G (SetLike.coe S), ∏ v ∈ S, z v

/-- **Deletion of a vertex.** The independent sets of `Λ` either avoid `v`, or contain it and
otherwise avoid its neighbours. -/
theorem sum_prod_isIndepSet_eq_add [CommSemiring R] (z : V → R) {Λ : Finset V} {v : V}
    (hv : v ∈ Λ) :
    Ξ[z, Λ] = Ξ[z, Λ.erase v] + z v * Ξ[z, (Λ.erase v).filter fun u ↦ ¬G.Adj v u] := by
  have hsplit : Λ.powerset = (Λ.erase v).powerset ∪ (Λ.erase v).powerset.image (insert v) := by
    conv_lhs => rw [← insert_erase hv]
    exact powerset_insert _ _
  have hnot {S : Finset V} (hS : S ∈ (Λ.erase v).powerset) : v ∉ S := fun h ↦
    (mem_erase.1 (mem_powerset.1 hS h)).1 rfl
  rw [sum_filter, hsplit, sum_union, ← sum_filter, sum_image]
  · have hind (S : Finset V) (hS : v ∉ S) : G.IsIndepSet (insert v S : Finset V) ↔
        G.IsIndepSet (S : Set V) ∧ ∀ u ∈ S, ¬G.Adj v u := by
      rw [isIndepSet_iff, isIndepSet_iff, coe_insert, Set.pairwise_insert_of_notMem
        (mem_coe.not.2 hS)]
      simp only [mem_coe, G.adj_comm _ v, and_self]
    have h : ((Λ.erase v).filter fun u ↦ ¬G.Adj v u).powerset.filter
        (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) =
        (Λ.erase v).powerset.filter fun S : Finset V ↦ G.IsIndepSet (insert v S : Finset V) := by
      ext S
      simp only [mem_filter, mem_powerset, subset_iff (s₁ := S), mem_filter, forall_and]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, (hind S (hnot (mem_powerset.2 h1))).2 ⟨h3, h2⟩⟩,
        fun ⟨h1, h2⟩ ↦ have h3 := (hind S (hnot (mem_powerset.2 h1))).1 h2
          ⟨⟨h1, h3.2⟩, h3.1⟩⟩
    rw [h, mul_sum, sum_filter fun S : Finset V ↦ G.IsIndepSet (insert v S : Finset V)]
    congr 1
    refine sum_congr rfl fun S hS ↦ ?_
    rw [prod_insert (hnot hS)]
  · intro S hS T hT h
    rw [← erase_insert (hnot hS), h, erase_insert (hnot hT)]
  · refine Finset.disjoint_left.2 fun S hS h ↦ ?_
    obtain ⟨T, -, rfl⟩ := mem_image.1 h
    exact hnot hS (mem_insert_self _ _)

variable [NormedCommRing R] [NormOneClass R] [G.LocallyFinite] {z : V → R} {r : V → ℝ}

omit [G.LocallyFinite] [NormOneClass R] in
/-- If removing any one vertex of a subset of `A` costs at most its factor, then removing a set
`T` of vertices costs at most the product of the factors. -/
private lemma norm_sdiff_mul_prod_le (hr1 : ∀ v, r v < 1) {A : Finset V}
    (h : ∀ B ⊆ A, ∀ u ∈ B, ‖Ξ[z, B] - Ξ[z, B.erase u]‖ ≤ r u * ‖Ξ[z, B.erase u]‖)
    {T : Finset V} (hT : T ⊆ A) : ‖Ξ[z, A \ T]‖ * ∏ u ∈ T, (1 - r u) ≤ ‖Ξ[z, A]‖ := by
  induction T using Finset.induction with
  | empty => simp
  | insert u T hu ih =>
    have huA : u ∈ A \ T := mem_sdiff.2 ⟨hT (mem_insert_self _ _), hu⟩
    refine le_trans ?_ (ih ((subset_insert _ _).trans hT))
    rw [prod_insert hu, ← mul_assoc, sdiff_insert]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun x _ ↦ (sub_nonneg.2 (hr1 x).le))
    have h1 := h _ sdiff_subset u huA
    have h2 := norm_sub_norm_le (Ξ[z, (A \ T).erase u]) (Ξ[z, A \ T])
    rw [norm_sub_rev] at h2
    linarith

omit [NormOneClass R] in
/-- **Dobrushin's criterion** (Scott and Sokal, Theorem 5.1). If `‖z v‖ ≤ r v ∏_{u ∼ v} (1 - r u)`
with `0 ≤ r < 1`, then removing a vertex `v` changes the independence polynomial by a relative
amount at most `r v`. -/
theorem norm_sum_prod_isIndepSet_sub_le (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v < 1)
    (hz : ∀ v, ‖z v‖ ≤ r v * ∏ u ∈ G.neighborFinset v, (1 - r u)) (Λ : Finset V) {v : V}
    (hv : v ∈ Λ) : ‖Ξ[z, Λ] - Ξ[z, Λ.erase v]‖ ≤ r v * ‖Ξ[z, Λ.erase v]‖ := by
  induction Λ using Finset.strongInduction generalizing v with
  | H Λ ih =>
    set A := Λ.erase v with hA
    set T := A.filter (G.Adj v) with hT
    have hsub : A.filter (fun u ↦ ¬G.Adj v u) = A \ T := by
      ext u
      simp only [hT, mem_sdiff, mem_filter]
      tauto
    have h := norm_sdiff_mul_prod_le G hr1 (z := z) (A := A)
      (fun B hB u hu ↦ ih B (hB.trans_ssubset (erase_ssubset hv)) hu) (filter_subset (G.Adj v) A)
    rw [G.sum_prod_isIndepSet_eq_add z hv, add_sub_cancel_left, ← hA, hsub]
    refine (norm_mul_le _ _).trans ?_
    have hnbr : ∏ u ∈ G.neighborFinset v, (1 - r u) ≤ ∏ u ∈ T, (1 - r u) := by
      have hTN : T ⊆ G.neighborFinset v := fun u hu ↦
        (G.mem_neighborFinset v u).2 (mem_filter.1 hu).2
      rw [← prod_sdiff hTN]
      exact mul_le_of_le_one_left (prod_nonneg fun x _ ↦ sub_nonneg.2 (hr1 x).le)
        (Finset.prod_le_one₀ (fun x _ ↦ sub_nonneg.2 (hr1 x).le) fun x _ ↦ sub_le_self _ (hr0 x))
    refine (mul_le_mul_of_nonneg_right ((hz v).trans
      (mul_le_mul_of_nonneg_left hnbr (hr0 v))) (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (∏ u ∈ T, (1 - r u))]
    exact mul_le_mul_of_nonneg_left h (hr0 v)

variable (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v < 1)
  (hz : ∀ v, ‖z v‖ ≤ r v * ∏ u ∈ G.neighborFinset v, (1 - r u))
include hr0 hr1 hz

/-- Under Dobrushin's criterion, `∏ (1 - r v) ≤ ‖Z Λ‖`. -/
theorem prod_one_sub_le_norm_sum_prod_isIndepSet (Λ : Finset V) :
    ∏ v ∈ Λ, (1 - r v) ≤ ‖Ξ[z, Λ]‖ := by
  have h := norm_sdiff_mul_prod_le G hr1 (z := z) (A := Λ)
    (fun B _ u hu ↦ G.norm_sum_prod_isIndepSet_sub_le hr0 hr1 hz B hu) Subset.rfl
  have h1 : Ξ[z, (∅ : Finset V)] = 1 := by
    rw [powerset_empty, filter_true_of_mem, sum_singleton, prod_empty]
    simp
  rwa [sdiff_self, bot_eq_empty, h1, norm_one, one_mul] at h

/-- **The partition function has no zeros** in Dobrushin's polydisc. -/
theorem sum_prod_isIndepSet_ne_zero (Λ : Finset V) : Ξ[z, Λ] ≠ 0 :=
  norm_pos_iff.1 <| (prod_pos fun v _ ↦ sub_pos.2 (hr1 v)).trans_le
    (G.prod_one_sub_le_norm_sum_prod_isIndepSet hr0 hr1 hz Λ)

/-- Under Dobrushin's criterion, `‖Z Λ‖ ≤ ∏ (1 + r v)`. -/
theorem norm_sum_prod_isIndepSet_le_prod_one_add (Λ : Finset V) :
    ‖Ξ[z, Λ]‖ ≤ ∏ v ∈ Λ, (1 + r v) := by
  induction Λ using Finset.induction with
  | empty =>
    rw [powerset_empty, filter_true_of_mem, sum_singleton, prod_empty, prod_empty, norm_one]
    simp
  | insert v Λ hv ih =>
    have h := G.norm_sum_prod_isIndepSet_sub_le hr0 hr1 hz _ (mem_insert_self v Λ)
    rw [erase_insert hv] at h
    have h' := (norm_le_norm_add_norm_sub' (Ξ[z, insert v Λ]) (Ξ[z, Λ])).trans
      (add_le_add le_rfl h)
    rw [prod_insert hv]
    refine h'.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left ih ?_))
    linarith [hr0 v]

end SimpleGraph
