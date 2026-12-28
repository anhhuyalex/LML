/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.BoolPi
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.FactorGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Probability.Moments.Variance

/-!
# Independent sets as a factor graph

Krzakala–Zdeborová, Exercise 5.1 (2). The variables are the vertices of a graph `G` with the two
states `true` (in the set) and `false`, the factors are its edges, and the factor of an edge
forbids both endpoints being in the set. The partition function of this factor graph (with weight
`lam` per vertex of the set; `lam = 1` is the uniform distribution) is the independence
polynomial `∑_{S independent} lam ^ |S|`
(`FactorGraph.partition_independentSet`).
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace FactorGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The independence polynomial is the partition function of a factor graph.** -/
theorem partition_independentSet [DecidablePred fun S : Finset V => G.IsIndepSet (S : Set V)]
    (lam : ℝ≥0∞) :
    ∑ x : V → Bool, (∏ i, if x i then lam else 1) *
        ∏ e : G.edgeFinset, (if ∀ k : (e : Sym2 V).toFinset, x k then (0 : ℝ≥0∞) else 1) =
      ∑ S ∈ univ.filter fun S : Finset V => G.IsIndepSet (S : Set V), lam ^ S.card := by
  rw [sum_filter, ← Fintype.sum_pi_bool
    (fun S : Finset V => if G.IsIndepSet (S : Set V) then lam ^ S.card else 0)]
  refine sum_congr rfl fun x _ => ?_
  set e : Finset V := univ.filter fun i => x i = true with he
  have hS : ∀ i, i ∈ e ↔ x i = true := fun i => by simp [he]
  have h1 : ∏ i, (if x i then lam else 1) = lam ^ e.card := prod_ite_bool_eq_pow_card x lam
  have h2 : ∏ ed : G.edgeFinset, (if ∀ k : (ed : Sym2 V).toFinset, x k then (0 : ℝ≥0∞) else 1) =
      if G.IsIndepSet (e : Set V) then 1 else 0 := by
    have hall : ∀ z : Sym2 V, z ∈ G.edgeSet →
        ((∀ k : z.toFinset, x k) ↔ ∀ k ∈ z, k ∈ e) := fun z _ =>
      ⟨fun h k hk => (hS k).2 (h ⟨k, Sym2.mem_toFinset.2 hk⟩),
        fun h k => (hS k).1 (h k (Sym2.mem_toFinset.1 k.property))⟩
    by_cases hI : G.IsIndepSet (e : Set V)
    · simp only [hI, ↓reduceIte]
      refine prod_eq_one fun ed _ => ?_
      refine ite_eq_right_iff.2 fun h => ?_
      exfalso
      obtain ⟨z, hz⟩ := ed
      have h := (hall z (SimpleGraph.mem_edgeFinset.1 hz)).1 h
      induction z using Sym2.ind with
      | _ i j =>
        have hij := SimpleGraph.mem_edgeFinset.1 hz
        exact hI (h i (Sym2.mem_mk_left _ _)) (h j (Sym2.mem_mk_right _ _)) hij.ne hij
    · simp only [hI, ↓reduceIte]
      obtain ⟨i, hi, j, hj, hne, hadj⟩ : ∃ i, i ∈ (e : Set V) ∧ ∃ j, j ∈ (e : Set V) ∧
          i ≠ j ∧ G.Adj i j := by
        simpa [SimpleGraph.isIndepSet_iff, Set.Pairwise] using hI
      refine prod_eq_zero (i := ⟨s(i, j), SimpleGraph.mem_edgeFinset.2 hadj⟩) (mem_univ _) ?_
      refine ite_eq_left_iff.2 fun h => absurd ?_ h
      rw [hall _ hadj]
      intro k hk
      rcases Sym2.mem_iff.1 hk with rfl | rfl <;> assumption
  rw [h1, h2]
  by_cases h : G.IsIndepSet (e : Set V) <;> simp [h]

open MeasureTheory in
/-- The pairwise model on the incidence graph of the independent set factor graph has partition
function the independence polynomial (Exercise 5.1 (2), by `lintegral_pairWeight_incidence`). -/
theorem lintegral_pairWeight_independentSet
    [DecidablePred fun S : Finset V => G.IsIndepSet (S : Set V)] (lam : ℝ≥0∞) :
    ∫⁻ x, (incidence (fun e : G.edgeFinset => (e : Sym2 V).toFinset)).pairWeight
        (pairwiseWeight _ (fun _ (b : Bool) => if b then lam else 1)
          fun e (y : (e : Sym2 V).toFinset → Bool) => if ∀ k, y k then (0 : ℝ≥0∞) else 1)
        (pairwiseEdgeWeight _ Bool) pairwiseEdgeWeight_symm univ x
        ∂Measure.pi (fun _ => Measure.count) =
      ∑ S ∈ univ.filter fun S : Finset V => G.IsIndepSet (S : Set V), lam ^ S.card := by
  rw [lintegral_pairWeight_incidence]
  exact partition_independentSet G lam

end FactorGraph
