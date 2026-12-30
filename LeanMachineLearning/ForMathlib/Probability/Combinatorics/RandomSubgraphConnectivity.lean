/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.PivotalEdge
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.PivotalIsoperimetry
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The threshold for the connectivity of a random subgraph

Remove each edge of a finite `k`-edge-connected graph `G` independently with probability `p`. The
probability that the remaining graph is disconnected jumps from near `0` to near `1` in an interval
of length of order `1 / √k`. This is the application that gave Margulis' theorem its name.

## Main results

* `SimpleGraph.IsEdgeConnected.le_ncard_mem_pivotalSet`: the number of pivotal edges.
* `SimpleGraph.IsEdgeConnected.sqrt_mul_sub_le_quantile_sub_quantile`: the growth of the Gaussian
  quantile of the probability that the remaining graph is disconnected.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 10.12.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The sets of edges whose removal disconnects a graph form an increasing family. -/
theorem isUpperSet_setOf_not_preconnected_deleteEdges (G : SimpleGraph V) :
    IsUpperSet {s : Set (Sym2 V) | ¬(G.deleteEdges s).Preconnected} :=
  fun _ _ hst hs ht => hs (ht.mono (deleteEdges_anti hst))

/-- **The number of pivotal edges.** Let `G` be a `k`-edge-connected graph and `s` a finite set of
edges. If an edge of `s` is pivotal for the event that the removal of `s` disconnects `G`, then at
least `k` edges of `s` are. -/
theorem IsEdgeConnected.le_ncard_mem_pivotalSet {k : ℕ} (hG : G.IsEdgeConnected k)
    {s : Set (Sym2 V)} (hs : s.Finite) {e : Sym2 V} (he : e ∈ s)
    (hes : s ∈ pivotalSet {s | ¬(G.deleteEdges s).Preconnected} e) :
    k ≤ {f ∈ s | s ∈ pivotalSet {s | ¬(G.deleteEdges s).Preconnected} f}.ncard := by
  have h {f : Sym2 V} (hf : f ∈ s) :
      s ∈ pivotalSet {s | ¬(G.deleteEdges s).Preconnected} f ↔
        ¬(G.deleteEdges s).Preconnected ∧ (G.deleteEdges (s \ {f})).Preconnected := by
    rw [G.isUpperSet_setOf_not_preconnected_deleteEdges.pivotalSet_eq]
    simp [insert_eq_of_mem hf]
  have h1 := (h he).1 hes
  have h2 : {f ∈ s | s ∈ pivotalSet {s | ¬(G.deleteEdges s).Preconnected} f} =
      {f ∈ s | (G.deleteEdges (s \ {f})).Preconnected} :=
    Set.ext fun f => and_congr_right fun hf => (h hf).trans (and_iff_right h1.1)
  rw [h2, ← Nat.cast_le (α := ℕ∞), (hs.subset (sep_subset _ _)).cast_ncard_eq]
  exact hG.le_encard_setOf_preconnected_deleteEdges_sdiff h1.1 h1.2

/-- **The threshold for the connectivity of a random subgraph** (Boucheron, Lugosi and Massart,
Example 10.12). Remove each edge of the finite `k`-edge-connected graph `G`, `k ≥ 1`, independently
with probability `p`, and let `P p` be the probability that the remaining graph is disconnected.
Then `Φ⁻¹(P q) - Φ⁻¹(P p) ≥ √(e k) (q - p)` for `0 < p ≤ q < 1`. So `P` grows from `ε` to `1 - ε` in
an interval of length at most `2 Φ⁻¹(1 - ε) / √(e k)`. -/
theorem IsEdgeConnected.sqrt_mul_sub_le_quantile_sub_quantile [Countable V] [Nontrivial V]
    [Fintype G.edgeSet] {k : ℕ} (hk : k ≠ 0) (hG : G.IsEdgeConnected k) {p q : I}
    (hp : (0 : ℝ) < p) (hpq : p ≤ q) (hq : (q : ℝ) < 1) :
    √(Real.exp 1 * k) * (q - p) ≤
      (gaussianReal 0 1).quantile
          (setBer((G.edgeFinset : Set (Sym2 V)), q).real
            {s | ¬(G.deleteEdges s).Preconnected}) -
        (gaussianReal 0 1).quantile
          (setBer((G.edgeFinset : Set (Sym2 V)), p).real
            {s | ¬(G.deleteEdges s).Preconnected}) := by
  refine G.isUpperSet_setOf_not_preconnected_deleteEdges
    |>.sqrt_exp_one_mul_sub_le_quantile_sub_quantile ?_ ?_ (fun s hs e he hes =>
      Nat.cast_le.2 (hG.le_ncard_mem_pivotalSet (G.edgeFinset.finite_toSet.subset hs) he hes))
      hp hpq hq
  · obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have h : G.deleteEdges (G.edgeFinset : Set (Sym2 V)) = ⊥ := by simp
    rw [Set.mem_ofPred_eq, h]
    exact fun hc => hab (reachable_bot.1 (hc a b))
  · simpa using hG.preconnected (by exact_mod_cast hk)

end SimpleGraph
