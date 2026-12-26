/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Sums over graphs as sums over sets of edges

A graph on a finite set of vertices is the same as a set of edges of the complete graph. Hence a sum
over all graphs, or over the graphs with `M` edges, of a function of the set of edges is the sum of
this function over the subsets, or the `M`-subsets, of the edges of the complete graph.

## Main results

* `SimpleGraph.sum_edgeFinset_eq_sum_powerset`, `SimpleGraph.prod_edgeFinset_eq_prod_powerset`: the
  case of all graphs;
* `SimpleGraph.sum_filter_ncard_edgeSet_eq_sum_powersetCard`,
  `SimpleGraph.prod_filter_ncard_edgeSet_eq_prod_powersetCard`: the graphs with `M` edges.
-/

public section

open Finset

namespace SimpleGraph

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommMonoid R]
  [h₁ : ∀ G : SimpleGraph V, Fintype G.edgeSet] [h₂ : Fintype (⊤ : SimpleGraph V).edgeSet]

/-- Multiplying a function of the set of edges over all graphs is multiplying it over the sets of
edges of the complete graph. -/
@[to_additive /-- Summing a function of the set of edges over all graphs is summing it over the sets
of edges of the complete graph. -/]
theorem prod_edgeFinset_eq_prod_powerset (f : Finset (Sym2 V) → R) :
    ∏ G : SimpleGraph V, f G.edgeFinset = ∏ S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, f S := by
  classical
  obtain rfl : h₂ = h₁ ⊤ := Subsingleton.elim _ _
  have h := prod_filter_le_le_eq_prod_Icc_edgeFinset (⊥ : SimpleGraph V) ⊤ f
  have hIcc : Icc (⊥ : SimpleGraph V).edgeFinset (⊤ : SimpleGraph V).edgeFinset =
      (⊤ : SimpleGraph V).edgeFinset.powerset := by
    have hbot : (⊥ : SimpleGraph V).edgeFinset = ∅ := by
      rw [← coe_eq_empty, coe_edgeFinset, edgeSet_bot]
    ext S
    simp [hbot]
  simpa only [bot_le, le_top, and_self, filter_true, hIcc] using h

/-- Multiplying a function of the set of edges over the graphs with `M` edges is multiplying it over
the `M`-subsets of the edges of the complete graph. -/
@[to_additive /-- Summing a function of the set of edges over the graphs with `M` edges is summing
it over the `M`-subsets of the edges of the complete graph. -/]
theorem prod_filter_ncard_edgeSet_eq_prod_powersetCard (M : ℕ) (f : Finset (Sym2 V) → R) :
    ∏ G : SimpleGraph V with G.edgeSet.ncard = M, f G.edgeFinset =
      ∏ S ∈ (⊤ : SimpleGraph V).edgeFinset.powersetCard M, f S := by
  have hcard (G : SimpleGraph V) : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  simp only [hcard, powersetCard_eq_filter, prod_filter]
  exact prod_edgeFinset_eq_prod_powerset fun S => if #S = M then f S else 1

end SimpleGraph
