/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.FriedgutKalai
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import Mathlib.Data.Sym.NatCard
import Mathlib.Logic.Equiv.Fintype

/-!
# Every monotone graph property has a sharp threshold

A graph property is a set of graphs on the vertex set `V` which is invariant under isomorphisms.
The permutations of `V` act transitively on the pairs of vertices. So the theorem of Friedgut and
Kalai for families with a transitive group of symmetries applies to the random graph `G(V, p)`: the
probability of an increasing graph property grows from `ε` to `1 - ε` in an interval of length at
most `2 log ((1 - ε) / ε) / log N`, where `N` is the number of pairs of vertices.

## Main results

* `IsUpperSet.sub_mul_log_choose_le_of_binomialRandom_real_mem_Icc`: the sharp threshold.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Example 8.27.
* E. Friedgut and G. Kalai, *Every monotone graph property has a sharp threshold*, Proceedings of
  the American Mathematical Society 124 (1996), 2993-3002.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped SimpleGraph

variable {V : Type*}

/-- The symmetric group acts transitively on the edges of the complete graph. -/
private lemma exists_perm_sym2_map_eq {e f : Sym2 V} (he : ¬e.IsDiag) (hf : ¬f.IsDiag) :
    ∃ π : Equiv.Perm V, e.map π = f := by
  induction e with | _ a b
  induction f with | _ c d
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![a, b] ![c, d]
    (by simpa [Function.Injective, Fin.forall_fin_two, eq_comm] using he)
    (by simpa [Function.Injective, Fin.forall_fin_two, eq_comm] using hf)
  refine ⟨π, ?_⟩
  simpa using congrArg₂ (fun x y => s(x, y)) (hπ 0) (hπ 1)

/-- A permutation of the vertices permutes the edges of the graph. -/
private lemma fromEdgeSet_image_map (π : Equiv.Perm V) (A : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet (Sym2.map π '' A) = (SimpleGraph.fromEdgeSet A).map π := by
  ext a b
  obtain ⟨a, rfl⟩ := π.surjective a
  obtain ⟨b, rfl⟩ := π.surjective b
  have h : s(π a, π b) = Sym2.map π s(a, b) := rfl
  rw [SimpleGraph.fromEdgeSet_adj, h, (Sym2.map.injective π.injective).mem_set_image]
  simp [SimpleGraph.map_adj']

/-- **Every monotone graph property has a sharp threshold** (Friedgut and Kalai; van Handel,
Example 8.27): let `S` be an increasing set of graphs on `V` which contains with a graph all
isomorphic ones. If `G(V, p)` is in `S` with probability at least `ε` and `G(V, q)` is in `S` with
probability at most `1 - ε`, then `(q - p) log (|V| choose 2) ≤ 2 log ((1 - ε) / ε)`. -/
theorem IsUpperSet.sub_mul_log_choose_le_of_binomialRandom_real_mem_Icc [Finite V]
    {S : Set (SimpleGraph V)} (hS : IsUpperSet S)
    (hiso : ∀ (π : Equiv.Perm V), ∀ G ∈ S, G.map π ∈ S) {p q : I} (hpq : p ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ G(V, p).real S) (hq : G(V, q).real S ≤ 1 - ε) :
    ((q : ℝ) - p) * Real.log ((Nat.card V).choose 2) ≤ 2 * Real.log ((1 - ε) / ε) := by
  have := Fintype.ofFinite (Sym2.diagSetᶜ : Set (Sym2 V))
  set v : (Sym2.diagSetᶜ : Set (Sym2 V)) → Sym2 V := Subtype.val with hv
  set T : Set (Set (Sym2.diagSetᶜ : Set (Sym2 V))) :=
    {s | SimpleGraph.fromEdgeSet (v '' s) ∈ S} with hT
  have hSm : MeasurableSet S :=
    SimpleGraph.measurableEmbedding_edgeSet.measurableSet_image.1 .of_discrete
  have hlaw (r : I) : G(V, r).real S = setBer(Set.univ, r).real T := by
    have h := map_image_setBernoulli (f := v) Subtype.val_injective Set.univ r
    rw [Set.image_univ, Subtype.range_coe] at h
    rw [SimpleGraph.binomialRandom_eq_map, ← h, Measure.map_map .of_discrete .of_discrete,
      map_measureReal_apply .of_discrete hSm]
    rfl
  have hTup : IsUpperSet T := fun s t hst hs =>
    hS (SimpleGraph.fromEdgeSet_mono (Set.image_mono hst)) hs
  have hinv (i j : (Sym2.diagSetᶜ : Set (Sym2 V))) :
      ∃ e : Equiv.Perm (Sym2.diagSetᶜ : Set (Sym2 V)), e i = j ∧ ∀ s, e '' s ∈ T ↔ s ∈ T := by
    obtain ⟨π, hπ⟩ := exists_perm_sym2_map_eq i.property j.property
    let τ : Equiv.Perm (Sym2 V) := ⟨Sym2.map π, Sym2.map π.symm,
      fun e => by simp [Sym2.map_map], fun e => by simp [Sym2.map_map]⟩
    have hτ (e : Sym2 V) : e ∈ Sym2.diagSetᶜ ↔ τ e ∈ Sym2.diagSetᶜ :=
      (Sym2.isDiag_map π.injective).not.symm
    refine ⟨τ.subtypeEquiv hτ, Subtype.ext hπ, fun s => ?_⟩
    have hs : v '' (τ.subtypeEquiv hτ '' s) = Sym2.map π '' (v '' s) := by
      simp only [Set.image_image]
      rfl
    rw [hT, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hs, fromEdgeSet_image_map]
    refine ⟨fun h => ?_, hiso π _⟩
    simpa [SimpleGraph.map_map] using hiso π.symm _ h
  rw [hlaw] at hp hq
  have h := hTup.sub_mul_log_card_le_of_setBernoulli_real_mem_Icc hinv hpq hε hp hq
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Sym2.ncard_diagSet_compl] at h
