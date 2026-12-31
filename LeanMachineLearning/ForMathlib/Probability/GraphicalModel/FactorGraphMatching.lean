/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.BoolPi
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Matchings
import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.FactorGraphBethe
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.FactorGraph

/-!
# Matchings as a factor graph

Krzakala–Zdeborová, Exercise 6.3. The variables are the *edges* of a graph `G` with two states
`true` (in the matching) and `false`; the factors are the *vertices*, the factor at `v` forbids two
selected edges at `v`. With weight `lam` per selected edge the partition function is the matching
polynomial `G.matchingPartition ∅ lam = ∑_{M matching} lam ^ |M|`
(`FactorGraph.partition_matching`); with `lam = e^β` this is
the distribution of Exercise 6.3. Its belief propagation equations and Bethe free entropy are those
of Chapter 5 for this factor graph (`FactorGraph.prod_edge_bethe_eq_prod_vertex_bethe`).
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace FactorGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The matching polynomial is the partition function of a factor graph** whose variables are
the edges and whose factors are the vertices (at most one selected incident edge); `scope v` is
the set of edges at `v`. -/
theorem partition_matching (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) (lam : ℝ≥0∞) :
    ∑ x : G.edgeFinset → Bool, (∏ e, if x e then lam else 1) *
        ∏ v : V, (if (univ.filter fun k : scope v => x k = true).card ≤ 1 then
          (1 : ℝ≥0∞) else 0) = G.matchingPartition ∅ lam := by
  -- matchings as sets of edges of `G`
  have hval : G.matchingPartition ∅ lam = ∑ M ∈ univ.filter fun M : Finset G.edgeFinset =>
      ∀ v, (M.filter fun e : G.edgeFinset => v ∈ (e : Sym2 V)).card ≤ 1, lam ^ M.card := by
    have hcard (M : Finset G.edgeFinset) (v : V) :
        ((M.map (Function.Embedding.subtype _)).filter fun e => v ∈ e).card =
          (M.filter fun e : G.edgeFinset => v ∈ (e : Sym2 V)).card := by
      rw [filter_map, card_map]
      rfl
    rw [SimpleGraph.matchingPartition, SimpleGraph.matchingsAvoiding_empty]
    symm
    refine sum_bij (fun M _ => M.map (Function.Embedding.subtype _)) (fun M hM => ?_)
      (fun _ _ _ _ h => map_injective _ h) (fun N hN => ?_) fun M _ => by rw [card_map]
    · simp only [mem_filter, mem_univ, true_and] at hM
      refine mem_filter.2 ⟨mem_powerset.2 fun e he => ?_, fun v => (hcard M v).trans_le (hM v)⟩
      obtain ⟨f, _, rfl⟩ := mem_map.1 he
      exact f.property
    · rw [mem_filter, mem_powerset] at hN
      have hmap : (N.subtype (· ∈ G.edgeFinset)).map (Function.Embedding.subtype _) = N :=
        subtype_map_of_mem fun e he => hN.1 he
      refine ⟨N.subtype (· ∈ G.edgeFinset),
        mem_filter.2 ⟨mem_univ _, fun v => ?_⟩, hmap⟩
      rw [← hcard, hmap]
      exact hN.2 v
  rw [hval, sum_filter, ← Fintype.sum_pi_bool
    (fun M : Finset G.edgeFinset =>
      if ∀ v, (M.filter fun e : G.edgeFinset => v ∈ (e : Sym2 V)).card ≤ 1 then
        lam ^ M.card else 0)]
  refine sum_congr rfl fun x _ => ?_
  have hcard : ∀ v : V, (univ.filter fun k : scope v => x k = true).card =
      ((univ.filter fun i => x i = true).filter
        fun e : G.edgeFinset => v ∈ (e : Sym2 V)).card := fun v => by
    refine Finset.card_bij (fun k _ => (k : G.edgeFinset)) (fun k hk => ?_)
      (fun a _ b _ h => Subtype.ext h) (fun e he => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact ⟨hk, (hscope v k).1 k.property⟩
    · simp only [mem_filter, mem_univ, true_and] at he
      exact ⟨⟨e, (hscope v e).2 he.2⟩, by simpa using he.1, rfl⟩
  set M : Finset G.edgeFinset := univ.filter fun i => x i = true with hM
  rw [prod_ite_bool_eq_pow_card x lam, ← hM]
  simp only [hcard]
  by_cases h : ∀ v, (M.filter fun e : G.edgeFinset => v ∈ (e : Sym2 V)).card ≤ 1
  · have h1 : ∏ v : V, (if (M.filter fun e : G.edgeFinset => v ∈ (e : Sym2 V)).card ≤ 1 then
        (1 : ℝ≥0∞) else 0) = 1 := prod_eq_one fun v _ => by simp only [h v, ↓reduceIte]
    rw [h1, mul_one]
    simp only [h, implies_true, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    obtain ⟨v, hv⟩ := not_forall.1 h
    have h0 : (if (M.filter fun e : G.edgeFinset => v ∈ (e : Sym2 V)).card ≤ 1 then
        (1 : ℝ≥0∞) else 0) = 0 := by simp only [hv, ↓reduceIte]
    rw [prod_eq_zero (mem_univ v) h0, mul_zero]

open SimpleGraph in
omit [DecidableEq V] in
/-- The scope of a vertex `v` in the matching factor graph has cardinality `G.degree v`
(it is in bijection with `G.incidenceFinset v`). -/
theorem card_scope_eq_degree (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) (v : V) :
    (scope v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun e _ => (e : Sym2 V)) (fun e he => ?_)
    (fun _ _ _ _ h => Subtype.ext h) (fun e he => ?_)
  · rw [mem_incidenceFinset]
    exact ⟨mem_edgeFinset.1 e.property, (hscope v e).1 he⟩
  · rw [mem_incidenceFinset] at he
    exact ⟨⟨e, mem_edgeFinset.2 he.1⟩, (hscope v _).2 he.2, rfl⟩

open SimpleGraph in
omit [DecidableEq V] in
/-- **Handshake for the matching factor graph.** The scopes of the vertices (the edges at each
vertex) have `2 |E|` elements in total, because every edge has two endpoints. -/
theorem sum_card_scope_eq_two_mul_card_edgeFinset (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) :
    ∑ v, (scope v).card = 2 * G.edgeFinset.card := by
  rw [sum_congr rfl fun v _ => card_scope_eq_degree G scope hscope v,
    G.sum_degrees_eq_twice_card_edges]

open SimpleGraph in
omit [DecidableEq V] in
/-- **The factor graph of matchings of a tree is a tree.** Its incidence graph is the subdivision
of `G` (each edge is replaced by a path through its variable). -/
theorem isTree_incidence_matching (hG : G.IsTree) (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) : (incidence scope).IsTree := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := hG.connected.nonempty
  have hV : ∀ v : V, (incidence scope).Reachable (.inr v₀) (.inr v) := by
    intro v
    obtain ⟨w⟩ := hG.connected.preconnected v₀ v
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      have h1 : (incidence scope).Adj (.inl ⟨s(a, b), mem_edgeFinset.2 hab⟩) (.inr a) :=
        (hscope a _).2 (Sym2.mem_mk_left _ _)
      have h2 : (incidence scope).Adj (.inl ⟨s(a, b), mem_edgeFinset.2 hab⟩) (.inr b) :=
        (hscope b _).2 (Sym2.mem_mk_right _ _)
      exact (Reachable.trans (h1.symm.reachable.trans h2.reachable) ih)
  have hall : ∀ u, (incidence scope).Reachable (.inr v₀) u := by
    rintro (e | v)
    · have h : (incidence scope).Adj (.inr (e : Sym2 V).out.1) (.inl e) :=
        incidence_adj_inr_inl.2 ((hscope _ e).2 (Sym2.out_fst_mem _))
      exact (hV (e : Sym2 V).out.1).trans h.reachable
    · exact hV v
  have : Nonempty (G.edgeFinset ⊕ V) := ⟨.inr v₀⟩
  have hconn : (incidence scope).Connected :=
    ⟨fun u w => (hall u).symm.trans (hall w)⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hE := card_edgeFinset_incidence (scope := scope)
  have hsum := sum_card_scope_eq_two_mul_card_edgeFinset G scope hscope
  have hT := hG.card_edgeFinset
  have hN : Nat.card (incidence scope).edgeSet = (incidence scope).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, edgeFinset_card]
  rw [hN, hE, hsum, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

/-- **The Bethe formula for matchings** (Exercise 6.3 (b)). On a tree, with the belief
propagation messages `R` (edge to vertex) and `V` (vertex to edge) and their normalizations `χ`,
`ψ`, the matching polynomial `Z = ∑_M lam^|M|` satisfies
`Z ∏_{v ∈ e} Z^{ev} = ∏_e Z^e ∏_v Z^v`, where the vertex term has the closed form
`Z^v = ∏_{j ∋ v} χ_{j→v}(0) + ∑_{k ∋ v} χ_{k→v}(1) ∏_{j ≠ k} χ_{j→v}(0)`, and the messages
obey the belief propagation equations of Exercise 6.3 (a): `W_{v→e}(1) = ∏_{j ≠ e} R_{j→v}(0)`,
`W_{v→e}(0) = ∏_{j ≠ e} R_{j→v}(0) + ∑_{k ≠ e} R_{k→v}(1) ∏_{j ≠ e,k} R_{j→v}(0)`. -/
theorem matching_bethe (hG : G.IsTree) (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) (lam : ℝ≥0∞)
    (R : G.edgeFinset → V → Bool → ℝ≥0∞) (W : V → G.edgeFinset → Bool → ℝ≥0∞)
    (hR : ∀ e v, e ∈ scope v → ∀ s, R e v s = (if s then lam else 1) *
      ∏ b ∈ (univ.filter fun b => e ∈ scope b).erase v, W b e s)
    (hW : ∀ v e (h : e ∈ scope v) s, W v e s =
      if s then ∏ j ∈ (univ : Finset (scope v)).erase ⟨e, h⟩, R j v false else
        ∏ j ∈ (univ : Finset (scope v)).erase ⟨e, h⟩, R j v false +
          ∑ k ∈ (univ : Finset (scope v)).erase ⟨e, h⟩, R k v true *
            ∏ j ∈ ((univ : Finset (scope v)).erase ⟨e, h⟩).erase k, R j v false)
    (hR0 : ∀ e v, e ∈ scope v → ∑ s, R e v s ≠ 0)
    (hW0 : ∀ v e, e ∈ scope v → ∑ s, W v e s ≠ 0)
    (χ : G.edgeFinset → V → Bool → ℝ≥0∞) (ψ : V → G.edgeFinset → Bool → ℝ≥0∞)
    (hχ : ∀ e v s, χ e v s = R e v s * (∑ s', R e v s')⁻¹)
    (hψ : ∀ v e s, ψ v e s = W v e s * (∑ s', W v e s')⁻¹) :
    G.matchingPartition ∅ lam *
        ∏ e, ∏ v ∈ univ.filter (fun v => e ∈ scope v), ∑ s, χ e v s * ψ v e s =
      (∏ e, ∑ s, (if s then lam else 1) * ∏ v ∈ univ.filter (fun v => e ∈ scope v), ψ v e s) *
        ∏ v, (∏ j : scope v, χ j v false + ∑ k : scope v, χ k v true *
          ∏ j ∈ univ.erase k, χ j v false) := by
  have h := prod_edge_bethe_eq_prod_vertex_bethe (scope := scope) (Λ := Bool)
    (g := fun _ s => if s then lam else 1)
    (f := fun v y => if (univ.filter fun k : scope v => y k = true).card ≤ 1 then 1 else 0)
    (isTree_incidence_matching G hG scope hscope) R W hR
    (fun v e h s => by rw [hW v e h s, sum_pi_bool_card_le_one_pin]) hR0 hW0 χ ψ hχ hψ
  rw [← partition_matching G scope hscope lam]
  simpa only [sum_pi_bool_card_le_one] using h

end FactorGraph
