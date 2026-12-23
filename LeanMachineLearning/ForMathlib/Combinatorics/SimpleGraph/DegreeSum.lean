/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Degree sums

## Main result

* `SimpleGraph.sum_log_mul_pow_degree`: the sum over the vertices of `log (a * b ^ degree)`. This
  is the vertex part of a Bethe free entropy at messages which do not depend on the vertex.
-/

public section

open Finset Real

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of `log (a * b ^ degree)` over the vertices counts `log a` once per vertex and
`log b` twice per edge. -/
theorem sum_log_mul_pow_degree {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ i, log (a * b ^ G.degree i) =
      Fintype.card V * log a + 2 * G.edgeFinset.card * log b := by
  simp only [log_mul ha (pow_ne_zero _ hb), log_pow, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_mul]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

end SimpleGraph
