/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Sym2

/-!
# The edges of a complete graph as ordered pairs

On a linearly ordered set of vertices, every edge of the complete graph is `s(a, b)` for exactly one
pair with `a < b`.

## Main definitions

* `SimpleGraph.ltPairsEquivEdgeSetTop`: the pairs `a < b` are the edges of the complete graph.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [LinearOrder V]

/-- The pairs `(a, b)` with `a < b` are the edges `s(a, b)` of the complete graph. -/
noncomputable def ltPairsEquivEdgeSetTop :
    {p : V × V // p.1 < p.2} ≃ (⊤ : SimpleGraph V).edgeSet :=
  Equiv.ofBijective (fun p => ⟨s(p.val.1, p.val.2), p.property.ne⟩) <| by
    refine ⟨fun p q h => ?_, fun ⟨e, he⟩ => ?_⟩
    · obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Sym2.eq_iff.1 (congrArg Subtype.val h)
      · exact Subtype.ext (Prod.ext h h')
      · exact absurd (h ▸ h' ▸ p.property) q.property.not_gt
    · induction e with
      | _ a b =>
        obtain h | h := lt_or_gt_of_ne (show a ≠ b from he)
        · exact ⟨⟨(a, b), h⟩, rfl⟩
        · exact ⟨⟨(b, a), h⟩, Subtype.ext Sym2.eq_swap⟩

@[simp]
theorem coe_ltPairsEquivEdgeSetTop (p : {p : V × V // p.1 < p.2}) :
    (ltPairsEquivEdgeSetTop p : Sym2 V) = s(p.val.1, p.val.2) := rfl

end SimpleGraph
