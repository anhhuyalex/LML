/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.LatticeGraphDistance
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The number of edges of a walk of minimal weight

If all edges of a graph have weights in `[a, b]`, then a walk of minimal weight has at most `b / a`
times as many steps as the shortest walk. For first passage percolation on `ℤ ^ d` this means that
the minimal path from `0` to `v` has at most `(b / a) ‖v‖₁` edges.

## Main results

* `SimpleGraph.Walk.length_mul_le_of_forall_sum_le`: any graph.
* `SimpleGraph.Walk.length_le_of_forall_sum_le_latticeGraph`: the integer lattice.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.10.
-/

public section

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- **A walk of minimal weight has few edges.** Let the edges of `p` have weight at least `a` and
all edges weight at most `b`. If no walk with the same ends weighs less than `p`, then the length of
`p` times `a` is at most the graph distance of the ends times `b`. -/
theorem length_mul_le_of_forall_sum_le {K : Type*} [Semiring K] [PartialOrder K]
    [IsOrderedRing K] {u v : V} {X : Sym2 V → K} {a b : K} (p : G.Walk u v)
    (ha : ∀ e ∈ p.edges, a ≤ X e) (hb : ∀ e ∈ G.edgeSet, X e ≤ b)
    (hp : ∀ q : G.Walk u v, (p.edges.map X).sum ≤ (q.edges.map X).sum) :
    p.length * a ≤ G.dist u v * b := by
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have h1 := List.length_nsmul_le_sum (p.edges.map X) a (by simpa using ha)
  have h2 := List.sum_le_length_nsmul (q.edges.map X) b
    (by simpa using fun e he ↦ hb e (q.edges_subset_edgeSet he))
  rw [List.length_map, Walk.length_edges, nsmul_eq_mul] at h1 h2
  rw [hq] at h2
  exact h1.trans ((hp q).trans h2)

/-- **The length of the minimal path in first passage percolation** (Boucheron, Lugosi and Massart,
Exercise 3.10): if the weights on `ℤ ^ d` are in `[a, b]` with `a > 0`, then a path of minimal
weight from `x` to `y` has at most `(b / a) ‖y - x‖₁` edges. -/
theorem length_le_of_forall_sum_le_latticeGraph {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {x y : Fin d → ℤ} {X : Sym2 (Fin d → ℤ) → K} {a b : K}
    (ha0 : 0 < a) (p : (TauCeti.latticeGraph d).Walk x y)
    (ha : ∀ e ∈ p.edges, a ≤ X e) (hb : ∀ e ∈ (TauCeti.latticeGraph d).edgeSet, X e ≤ b)
    (hp : ∀ q : (TauCeti.latticeGraph d).Walk x y, (p.edges.map X).sum ≤ (q.edges.map X).sum) :
    (p.length : K) ≤ b / a * (∑ i, |y i - x i| : ℤ) := by
  rw [← dist_latticeGraph, div_mul_eq_mul_div, le_div_iff₀ ha0, mul_comm b]
  exact_mod_cast p.length_mul_le_of_forall_sum_le ha hb hp

end SimpleGraph.Walk
