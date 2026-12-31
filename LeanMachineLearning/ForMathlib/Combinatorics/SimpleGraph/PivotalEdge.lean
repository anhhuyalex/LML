/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Edges that reconnect a disconnected subgraph

Let `s` be a set of edges whose removal disconnects the graph `G`, such that `G` stays connected if
some edge of `s` is kept. Then `G` without `s` has exactly two components, and every edge of `G`
between them reconnects it. If `G` is `k`-edge-connected, then there are at least `k` such edges.

## Main results

* `SimpleGraph.IsEdgeConnected.le_encard_setOf_preconnected_deleteEdges_sdiff`: the lower bound for
  the number of edges that reconnect the graph.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}

/-- A set of vertices that is closed under adjacency contains the vertices reachable from it. -/
private theorem Reachable.mem_of_forall_adj {C : Set V} (hC : ∀ x y, G.Adj x y → x ∈ C → y ∈ C)
    {x y : V} (h : G.Reachable x y) (hx : x ∈ C) : y ∈ C := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hx
  | cons hab _ ih => exact ih (hC _ _ hab hx)

/-- If keeping the edge between `a` and `b` makes `G` without `s` connected, then each vertex is
connected to `a` or to `b` in `G` without `s`. -/
private theorem reachable_or_reachable_of_preconnected_sdiff {a b : V}
    (h : (G.deleteEdges (s \ {s(a, b)})).Preconnected) (x : V) :
    (G.deleteEdges s).Reachable a x ∨ (G.deleteEdges s).Reachable b x := by
  refine (h a x).mem_of_forall_adj
    (C := {x | (G.deleteEdges s).Reachable a x ∨ (G.deleteEdges s).Reachable b x})
    (fun x y hxy hx => ?_) (.inl .rfl)
  rw [deleteEdges_adj] at hxy
  by_cases hs : s(x, y) ∈ s
  · have he : s(x, y) = s(a, b) := by_contra fun hne => hxy.2 ⟨hs, hne⟩
    rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inr .rfl
    · exact .inl .rfl
  · have h' : (G.deleteEdges s).Reachable x y := (deleteEdges_adj.2 ⟨hxy.1, hs⟩).reachable
    exact hx.imp (·.trans h') (·.trans h')

/-- **The number of edges that reconnect the graph.** Let `G` be `k`-edge-connected, let the removal
of `s` disconnect `G`, and let `G` stay connected if the edge `e` of `s` is kept. Then at least `k`
edges of `s` have the property of `e`. -/
theorem IsEdgeConnected.le_encard_setOf_preconnected_deleteEdges_sdiff {k : ℕ∞}
    (hG : G.IsEdgeConnected k) (hs : ¬(G.deleteEdges s).Preconnected) {e : Sym2 V}
    (he : (G.deleteEdges (s \ {e})).Preconnected) :
    k ≤ {f ∈ s | (G.deleteEdges (s \ {f})).Preconnected}.encard := by
  induction e using Sym2.ind with | _ a b
  have hab := reachable_or_reachable_of_preconnected_sdiff he
  have hb : ¬(G.deleteEdges s).Reachable a b := fun h => hs fun x y =>
    have h1 (x : V) : (G.deleteEdges s).Reachable a x := (hab x).elim id h.trans
    (h1 x).symm.trans (h1 y)
  set D : Set (Sym2 V) := {f | ∃ x y, f = s(x, y) ∧ G.Adj x y ∧
    (G.deleteEdges s).Reachable a x ∧ ¬(G.deleteEdges s).Reachable a y}
  have hD : D ⊆ {f ∈ s | (G.deleteEdges (s \ {f})).Preconnected} := by
    rintro _ ⟨x, y, rfl, hxy, hx, hy⟩
    refine ⟨by_contra fun h => hy (hx.trans (deleteEdges_adj.2 ⟨hxy, h⟩).reachable), ?_⟩
    have hle : G.deleteEdges s ≤ G.deleteEdges (s \ {s(x, y)}) :=
      deleteEdges_anti Set.sdiff_subset
    have hadj : (G.deleteEdges (s \ {s(x, y)})).Adj x y := deleteEdges_adj.2 ⟨hxy, by simp⟩
    have h1 : (G.deleteEdges (s \ {s(x, y)})).Reachable a b :=
      ((hx.mono hle).trans hadj.reachable).trans (((hab y).resolve_left hy).symm.mono hle)
    have h2 (z : V) : (G.deleteEdges (s \ {s(x, y)})).Reachable a z :=
      (hab z).elim (·.mono hle) fun h => h1.trans (h.mono hle)
    exact fun z w => (h2 z).symm.trans (h2 w)
  refine le_trans (le_of_not_gt fun hlt => hb ?_) (Set.encard_le_encard hD)
  refine (hG a b hlt).mem_of_forall_adj (C := {x | (G.deleteEdges s).Reachable a x})
    (fun x y hxy hx => ?_) .rfl
  rw [deleteEdges_adj] at hxy
  exact by_contra fun hy => hxy.2 ⟨x, y, rfl, hxy.1, hx, hy⟩

end SimpleGraph
