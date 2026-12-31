/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Upper bounds for degrees and for the number of edges

## Main results

* `SimpleGraph.degree_comap_le`: a graph pulled back along an injective map, for example an induced
  subgraph, has smaller degrees.
* `SimpleGraph.two_mul_card_edgeFinset_le_card_mul`: a graph with degrees at most `z` has at most
  `|V| z / 2` edges.
-/

public section

namespace SimpleGraph

/-- **A graph pulled back along an injective map has smaller degrees.** -/
theorem degree_comap_le {V W : Type*} (G : SimpleGraph W) {f : V → W} (hf : Function.Injective f)
    (v : V) [Fintype ((G.comap f).neighborSet v)] [Fintype (G.neighborSet (f v))] :
    (G.comap f).degree v ≤ G.degree (f v) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn f (fun w hw => (G.mem_neighborFinset _ _).2
    (((G.comap f).mem_neighborFinset _ _).1 hw)) hf.injOn

/-- **A graph with degrees at most `z` has at most `|V| z / 2` edges.** -/
theorem two_mul_card_edgeFinset_le_card_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {z : ℕ} (hG : ∀ v, G.degree v ≤ z) :
    2 * G.edgeFinset.card ≤ Fintype.card V * z := by
  classical
  have h := Finset.sum_le_card_nsmul Finset.univ (fun v => G.degree v) z fun v _ => hG v
  rw [Finset.card_univ, smul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  convert G.sum_degrees_eq_twice_card_edges.symm using 2 <;> congr!

end SimpleGraph
