/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting connected vertex sets

In a graph of maximum degree `Δ` there are at most `Δ ^ (2 n)` connected sets of `n` vertices
containing a given vertex: each of them is the set of vertices visited by a closed walk of length
`2 (n - 1)` from that vertex.

## Main results

* `SimpleGraph.exists_walk_support_toFinset_eq`: a closed walk visiting exactly a connected set.
* `SimpleGraph.card_le_pow_of_forall_preconnected`: the count.

## References

* The standard "lattice animal" bound; see S. Friedli and Y. Velenik, *Statistical Mechanics of
  Lattice Systems*, Cambridge University Press (2017), Lemma 3.38.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- **A closed walk around a connected set.** If every subset `T` of `S` containing `v` other than
`S` has a neighbour in `S \ T`, then some walk from `v` to `v` of length `2 (|S| - 1)` visits
exactly the vertices of `S`. -/
theorem exists_walk_support_toFinset_eq {S : Finset V} {v : V} (hv : v ∈ S)
    (hS : ∀ T ⊂ S, v ∈ T → ∃ u ∈ T, ∃ w ∈ S \ T, G.Adj u w) :
    ∃ p : G.Walk v v, p.length = 2 * (S.card - 1) ∧ p.support.toFinset = S := by
  suffices h : ∀ k < S.card, ∃ T ⊆ S, v ∈ T ∧ T.card = k + 1 ∧
      ∃ p : G.Walk v v, p.length = 2 * k ∧ p.support.toFinset = T by
    have h0 : 0 < S.card := card_pos.2 ⟨v, hv⟩
    obtain ⟨T, hTS, -, hcard, p, hp, hsupp⟩ := h (S.card - 1) (by omega)
    have hT : T = S := eq_of_subset_of_card_le hTS (by omega)
    exact ⟨p, hp, hT ▸ hsupp⟩
  intro k
  induction k with
  | zero =>
    exact fun _ ↦ ⟨{v}, singleton_subset_iff.2 hv, mem_singleton_self v, rfl, .nil, rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hTS, hvT, hcard, p, hp, hsupp⟩ := ih (by omega)
    have hne : T ≠ S := fun h ↦ by rw [h] at hcard; omega
    obtain ⟨u, hu, w, hw, huw⟩ := hS T (hTS.ssubset_of_ne hne) hvT
    obtain ⟨hwS, hwT⟩ := mem_sdiff.1 hw
    have hup : u ∈ p.support := by rwa [← List.mem_toFinset, hsupp]
    refine ⟨insert w T, insert_subset hwS hTS, mem_insert_of_mem hvT,
      by rw [card_insert_of_notMem hwT, hcard],
      (p.takeUntil u hup).append (.cons huw (.cons huw.symm (p.dropUntil u hup))), ?_, ?_⟩
    · have := congrArg Walk.length (p.take_spec hup)
      rw [Walk.length_append] at this
      simp only [Walk.length_append, Walk.length_cons]
      omega
    · ext x
      have hx : x ∈ T ↔ x ∈ (p.takeUntil u hup).support ∨ x ∈ (p.dropUntil u hup).support := by
        rw [← hsupp, List.mem_toFinset, ← Walk.mem_support_append_iff, p.take_spec hup]
      have hu' : u ∈ (p.takeUntil u hup).support := Walk.end_mem_support _
      simp only [List.mem_toFinset, Walk.mem_support_append_iff, Walk.support_cons,
        List.mem_cons, mem_insert, hx]
      grind

variable [Fintype V] [DecidableRel G.Adj]

/-- A vertex of degree at most `Δ` everywhere has at most `Δ ^ k` walks of length `k`. -/
private lemma sum_card_finsetWalkLength_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) (v : V) :
    ∑ w, (G.finsetWalkLength k v w).card ≤ Δ ^ k := by
  induction k generalizing v with
  | zero =>
    have (w : V) : (G.finsetWalkLength 0 v w).card = if v = w then 1 else 0 := by
      split_ifs with h
      · subst h
        simp [finsetWalkLength]
      · simp [finsetWalkLength, h]
    simp [this]
  | succ k ih =>
    have (w : V) : (G.finsetWalkLength (k + 1) v w).card ≤
        ∑ u : G.neighborSet v, (G.finsetWalkLength k u w).card := by
      rw [finsetWalkLength]
      exact card_biUnion_le.trans (sum_le_sum fun u _ ↦ (card_map _).le)
    refine (sum_le_sum fun w _ ↦ this w).trans ?_
    rw [sum_comm, pow_succ']
    refine (sum_le_sum fun (u : G.neighborSet v) _ ↦ ih u).trans ?_
    rw [sum_const, smul_eq_mul, card_univ, card_neighborSet_eq_degree]
    exact Nat.mul_le_mul_right _ (hΔ v)

/-- **Counting connected sets**: in a graph of maximum degree `Δ`, a family of `n`-element vertex
sets containing `v`, each connected in the sense of `exists_walk_support_toFinset_eq`, has at most
`Δ ^ (2 (n - 1))` members. -/
theorem card_le_pow_of_forall_preconnected {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) (n : ℕ)
    (A : Finset (Finset V)) (hv : ∀ S ∈ A, v ∈ S) (hn : ∀ S ∈ A, S.card = n)
    (hS : ∀ S ∈ A, ∀ T ⊂ S, v ∈ T → ∃ u ∈ T, ∃ w ∈ S \ T, G.Adj u w) :
    A.card ≤ Δ ^ (2 * (n - 1)) := by
  set W := univ.biUnion fun w ↦
    (G.finsetWalkLength (2 * (n - 1)) v w).image fun p ↦ p.support.toFinset
  have hsub : A ⊆ univ.biUnion fun w : V ↦ if w = v then
      (G.finsetWalkLength (2 * (n - 1)) v v).image fun p ↦ p.support.toFinset else ∅ := by
    intro S hSA
    obtain ⟨p, hp, hsupp⟩ := exists_walk_support_toFinset_eq (hv S hSA) (hS S hSA)
    rw [hn S hSA] at hp
    refine mem_biUnion.2 ⟨v, mem_univ _, ?_⟩
    rw [ite_eq_left rfl]
    exact mem_image.2 ⟨p, mem_finsetWalkLength_iff.2 hp, hsupp⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine le_trans (sum_le_sum fun w _ ↦ ?_)
    (sum_card_finsetWalkLength_le hΔ (2 * (n - 1)) v)
  split_ifs with h
  · subst h
    exact card_image_le
  · simp

end SimpleGraph
