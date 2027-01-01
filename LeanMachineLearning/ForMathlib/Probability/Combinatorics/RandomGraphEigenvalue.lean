/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeCount

/-!
# The mean of the largest eigenvalue of a random graph

The largest eigenvalue of the adjacency matrix of a graph is at least the average degree. The mean
of the average degree of the binomial random graph on `n` vertices is `(n - 1) p`. So the mean of
the largest eigenvalue is at least `(n - 1) p`.

## Main results

* `SimpleGraph.card_sub_one_mul_le_integral_largestEigenvalue`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.11.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

open Classical in
/-- **The mean of the largest eigenvalue of `G(V, p)`** is at least `(|V| - 1) p` (Boucheron, Lugosi
and Massart, Exercise 3.11). -/
theorem card_sub_one_mul_le_integral_largestEigenvalue (p : I) :
    ((Fintype.card V : ℝ) - 1) * p ≤ ∫ G : SimpleGraph V, G.largestEigenvalue ∂G(V, p) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hn
  have h1 : (Fintype.card V : ℝ) * ((Fintype.card V - 1) * p) =
      ∫ G : SimpleGraph V, 2 * (G.edgeSet.ncard : ℝ) ∂G(V, p) := by
    rw [integral_const_mul, integral_ncard_edgeSet_binomialRandom, Nat.card_eq_fintype_card,
      Nat.cast_choose_two]
    ring
  rw [h1, ← integral_const_mul]
  refine integral_mono .of_finite .of_finite fun G ↦ ?_
  have h2 := G.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue
  rwa [← Set.ncard_coe_finset, coe_edgeFinset] at h2

end SimpleGraph
