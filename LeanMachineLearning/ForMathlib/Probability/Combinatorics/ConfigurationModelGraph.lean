/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelCycles
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The configuration model: the graph of a pairing

A pairing `P` of the half-edges `H`, with the vertex map `vert : H → V`, joins the vertices
`vert a` and `vert b` for every block `{a, b}` of `P`.  Loops and multiple edges are forgotten:
the graph of the pairing is the simple graph on `V` whose edges are the pairs of distinct vertices
carrying the two half-edges of a block.

## Main results

* `Finpartition.Pairing.graph`: the simple graph of a pairing;
* `Finpartition.Pairing.exists_mem_rootedCycles_of_adj`: a closed chain of `k ≥ 3` distinct
  vertices, each adjacent to the next, is the vertex sequence of a rooted directed cycle skeleton
  `q ∈ rootedCycles vert k` whose blocks all lie in `P`;
* `Finpartition.Pairing.exists_mem_rootedCycles_of_isCycle`: the same for a cycle of the graph, of
  length `p.length`.

Together with `prod_mul_sum_card_filter_blocks_subset_parts` this bounds the probability that the
graph of a uniform pairing contains a cycle by the mean number of rooted cycle skeletons.
-/

@[expose] public section

open Finset

namespace Finpartition.Pairing

section FinRotate

variable {k : ℕ}

/-- The rotation `i ↦ i + 1 (mod k)` of `Fin k`, in terms of the underlying natural numbers. -/
theorem val_finRotate (i : Fin k) :
    (finRotate k i : ℕ) = if (i : ℕ) + 1 = k then 0 else (i : ℕ) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.pos; omega⟩
  rw [coe_finRotate]
  simp [Fin.ext_iff]

/-- For `k ≥ 3` the rotation moves every point, and so does its square. -/
theorem finRotate_ne_and_finRotate_finRotate_ne (hk : 3 ≤ k) (j : Fin k) :
    finRotate k j ≠ j ∧ finRotate k (finRotate k j) ≠ j := by
  have h1 := val_finRotate j
  have h2 := val_finRotate (finRotate k j)
  have hj := j.isLt
  constructor <;> intro h <;> simp only [Fin.ext_iff] at h <;> split_ifs at h1 h2 <;> omega

end FinRotate

variable {H V : Type*} [Fintype H] [DecidableEq H]

/-- **The graph of a pairing**: the simple graph on the vertices `V` of the configuration model
in which `u ≠ v` are adjacent when some block of the pairing `P` carries a half-edge at `u` and a
half-edge at `v`. -/
def graph (vert : H → V) (P : Pairing (univ : Finset H)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ B ∈ P.1.parts, (∃ h ∈ B, vert h = u) ∧ ∃ h ∈ B, vert h = v
  symm := ⟨fun _ _ ⟨hne, B, hB, hu, hv⟩ => ⟨hne.symm, B, hB, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [DecidableEq V]

/-- **A closed chain of distinct adjacent vertices comes from a rooted cycle skeleton**: if
`c : Fin k → V` is injective with `k ≥ 3` and each `c i` is adjacent to `c (i + 1)` in the graph of
the pairing `P`, then some `q ∈ rootedCycles vert k` has vertex sequence `c` and all its blocks
`{a_{i+1}, b_i}` in `P`.

Informal proof: pick a block `B_i = {x_i, y_i}` of `P` with `vert x_i = c i` and
`vert y_i = c (i + 1)`, and set `q i = (y_{i-1}, x_i)`.  Then `vert (q i).1 = vert (q i).2 = c i`,
the blocks `{(q (i+1)).1, (q i).2} = {y_i, x_i} = B_i` lie in `P`, and `y_{i-1} ≠ x_i` since
otherwise `B_{i-1} = B_i` would contain the vertices `c (i-1)`, `c i`, `c (i+1)`, which are three
distinct vertices of a two-element block. -/
theorem exists_mem_rootedCycles_of_adj (vert : H → V) (P : Pairing (univ : Finset H)) {k : ℕ}
    (hk : 3 ≤ k) {c : Fin k → V} (hc : Function.Injective c)
    (hadj : ∀ i, (graph vert P).Adj (c i) (c (finRotate k i))) :
    ∃ q ∈ rootedCycles vert k, (∀ i, vert (q i).1 = c i) ∧
      (univ.image fun i : Fin k => ({(q (finRotate k i)).1, (q i).2} : Finset H)) ⊆
        P.1.parts := by
  set σ := finRotate k with hσ
  have hblock : ∀ i, ∃ B ∈ P.1.parts, ∃ x ∈ B, ∃ y ∈ B, vert x = c i ∧ vert y = c (σ i) :=
    fun i => by
      obtain ⟨-, B, hB, ⟨x, hx, hxv⟩, y, hy, hyv⟩ := hadj i
      exact ⟨B, hB, x, hx, y, hy, hxv, hyv⟩
  choose B hB x hxB y hyB hxv hyv using hblock
  have hxy : ∀ i, x i ≠ y i := fun i h => (hadj i).1 (by rw [← hxv, ← hyv, h])
  have hBxy : ∀ i, B i = {x i, y i} := fun i =>
    (Finset.eq_of_subset_of_card_le (by grind) (by rw [P.2 _ (hB i), card_pair (hxy i)])).symm
  -- the vertex of the first half-edge of `q i = (y (σ⁻¹ i), x i)`
  have hqv : ∀ i, vert (y (σ.symm i)) = c i := fun i => by simp [hyv]
  refine ⟨fun i => (y (σ.symm i), x i), ?_, hqv, ?_⟩
  · simp only [rootedCycles, mem_filter, mem_univ, true_and]
    refine ⟨fun i => ⟨by rw [hqv, hxv], fun h => ?_⟩, fun i j hij => hc (by rwa [← hqv, ← hqv])⟩
    -- `y j = x (σ j)` forces the blocks `B j` and `B (σ j)` to coincide
    obtain ⟨j, rfl⟩ := σ.surjective i
    simp only [Equiv.symm_apply_apply] at h
    have hBj : B j = B (σ j) := P.1.eq_of_mem_parts (hB j) (hB (σ j)) (hyB j) (h ▸ hxB (σ j))
    have hxj : x j ∈ ({x (σ j), y (σ j)} : Finset H) := by rw [← hBxy, ← hBj]; exact hxB j
    obtain ⟨hne1, hne2⟩ := finRotate_ne_and_finRotate_finRotate_ne hk j
    rcases mem_insert.1 hxj with h' | h'
    · exact hne1 (hc (by rw [← hxv, ← hxv, h'])).symm
    · exact hne2 (hc (by rw [← hxv, ← hyv, mem_singleton.1 h'])).symm
  · intro Bi hBi
    obtain ⟨i, -, rfl⟩ := mem_image.1 hBi
    simpa [hBxy, Finset.pair_comm] using hB i

/-- **A cycle of the graph of a pairing comes from a rooted cycle skeleton**: a cycle `p` of the
graph of `P` is the vertex sequence `i ↦ p.getVert i` of some `q ∈ rootedCycles vert p.length`
all of whose blocks lie in `P`. -/
theorem exists_mem_rootedCycles_of_isCycle (vert : H → V) (P : Pairing (univ : Finset H)) {u : V}
    {p : (graph vert P).Walk u u} (hp : p.IsCycle) :
    ∃ q ∈ rootedCycles vert p.length, (∀ i, vert (q i).1 = p.getVert i) ∧
      (univ.image fun i : Fin p.length => ({(q (finRotate p.length i)).1, (q i).2} : Finset H)) ⊆
        P.1.parts := by
  refine exists_mem_rootedCycles_of_adj vert P hp.three_le_length
    (c := fun i : Fin p.length => p.getVert i) ?_ fun i => ?_
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij)
  · rw [val_finRotate]
    split_ifs with h
    · simpa [Walk.getVert_length, h] using p.adj_getVert_succ (i := i) i.2
    · exact p.adj_getVert_succ i.2

end Finpartition.Pairing
