/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The first edge that leaves a set

A walk from a set `S` to its complement has a first edge that leaves `S`, and the walk before that
edge stays in `S`. Mathlib's `SimpleGraph.Walk.exists_boundary_dart` gives an edge that leaves `S`
without the second property.

## Main results

* `SimpleGraph.Reachable.exists_adj_boundary`: the first exit of a set.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {a z : V}

/-- If `z ∉ S` is reachable from `a ∈ S`, then some edge `xy` leaves `S`, with `x` reachable from
`a` along edges with both ends in `S`. -/
theorem Reachable.exists_adj_boundary (h : G.Reachable a z) (ha : a ∈ S) (hz : z ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ (G ⊓ fromEdgeSet S.sym2).Reachable a x := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd ha hz
  | @cons u v w hadj p ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, hx, y, hy, hxy, hr⟩ := ih hv hz
      have huv : (G ⊓ fromEdgeSet S.sym2).Adj u v :=
        ⟨hadj, (fromEdgeSet_adj _).2 ⟨Set.mk_mem_sym2_iff.2 ⟨ha, hv⟩, hadj.ne⟩⟩
      exact ⟨x, hx, y, hy, hxy, huv.reachable.trans hr⟩
    · exact ⟨u, ha, v, hv, hadj, .refl _⟩

end SimpleGraph
