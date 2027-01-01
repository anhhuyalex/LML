/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic

/-!
# The Cartesian product of a family of graphs

Mathlib has the Cartesian product `G □ H` of two graphs. Here is the product of a family `G i` of
graphs: its vertices are the functions `x` with `x i` a vertex of `G i`, and two vertices are
neighbours if they differ in exactly one coordinate, where their values are neighbours. The discrete
torus is the product of cycles, and the Hamming graph is the product of complete graphs.

## Main definitions

* `SimpleGraph.boxPi G`: the Cartesian product of the graphs `G i`.

## Main results

* `SimpleGraph.isVertexTransitive_boxPi`: products of vertex-transitive graphs are
  vertex-transitive.
* `SimpleGraph.isRegularOfDegree_boxPi`: the degrees of the factors are added.
* `SimpleGraph.adjMatrix_boxPi_apply`: the adjacency matrix of a product.
-/

@[expose] public section

namespace SimpleGraph

variable {ι : Type*} {α : ι → Type*}

/-- **The Cartesian product of a family of graphs.** Two vertices are neighbours if they differ in
exactly one coordinate, and their values at this coordinate are neighbours. -/
def boxPi (G : ∀ i, SimpleGraph (α i)) : SimpleGraph (∀ i, α i) where
  Adj x y := ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j
  symm := ⟨fun _ _ ⟨i, h, h'⟩ => ⟨i, h.symm, fun j hj => (h' j hj).symm⟩⟩
  loopless := ⟨fun x ⟨i, h, _⟩ => (G i).loopless.irrefl (x i) h⟩

theorem boxPi_adj {G : ∀ i, SimpleGraph (α i)} {x y : ∀ i, α i} :
    (boxPi G).Adj x y ↔ ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j := .rfl

/-- The Cartesian product of vertex-transitive graphs is vertex-transitive. -/
theorem isVertexTransitive_boxPi {G : ∀ i, SimpleGraph (α i)}
    (hG : ∀ i, (G i).IsVertexTransitive) : (boxPi G).IsVertexTransitive := by
  refine isVertexTransitive_iff.2 fun x y => ?_
  choose φ hφ using fun i => isVertexTransitive_iff.1 (hG i) (x i) (y i)
  exact ⟨⟨Equiv.piCongrRight fun i => (φ i).toEquiv, by
    simp [boxPi_adj, fun i => (φ i).map_adj_iff]⟩, funext hφ⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (α i)]

/-- **The adjacency matrix of a Cartesian product** is the sum over the factors `i` of the product
of the adjacency matrix of the factor `i` with the identity matrices of the other factors. -/
theorem adjMatrix_boxPi_apply (R : Type*) [CommSemiring R] (G : ∀ i, SimpleGraph (α i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (boxPi G).Adj] (x y : ∀ i, α i) :
    (boxPi G).adjMatrix R x y =
      ∑ i, ∏ j, if j = i then (G j).adjMatrix R (x j) (y j) else if x j = y j then 1 else 0 := by
  by_cases h : (boxPi G).Adj x y
  · obtain ⟨i, hi, hj⟩ := h
    rw [adjMatrix_apply, ite_eq_left (boxPi_adj.2 ⟨i, hi, hj⟩), Finset.sum_eq_single i]
    · exact (Finset.prod_eq_one fun j _ => by
        by_cases h : j = i
        · subst h
          simp [hi]
        · simp [h, hj j h]).symm
    · intro k _ hk
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hk.symm, hi.ne]
    · simp
  · rw [adjMatrix_apply, ite_eq_right h]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hi : (G i).Adj (x i) (y i)
    · obtain ⟨j, hj, hne⟩ : ∃ j ≠ i, x j ≠ y j := by
        by_contra! h2
        exact h ⟨i, hi, h2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hne])
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [∀ i, DecidableEq (α i)] in
/-- The Cartesian product of regular graphs of the degrees `z i` is regular of degree `∑ i, z i`. -/
theorem isRegularOfDegree_boxPi [∀ i, Fintype (α i)] {G : ∀ i, SimpleGraph (α i)}
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (boxPi G).Adj] {z : ι → ℕ}
    (hG : ∀ i, (G i).IsRegularOfDegree (z i)) : (boxPi G).IsRegularOfDegree (∑ i, z i) := by
  classical
  intro x
  have h (i : ι) (a : α i) : ∑ b, (G i).adjMatrix ℕ a b = z i := by
    simp [adjMatrix_apply, ← hG i a, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  calc (boxPi G).degree x = ∑ y, (boxPi G).adjMatrix ℕ x y := by
        simp [adjMatrix_apply, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    _ = ∑ i, ∏ j, ∑ b, if j = i then (G j).adjMatrix ℕ (x j) b else if x j = b then 1 else 0 := by
        simp only [adjMatrix_boxPi_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Fintype.prod_sum fun j b =>
          if j = i then (G j).adjMatrix ℕ (x j) b else if x j = b then 1 else 0).symm
    _ = ∑ i, z i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp only [ite_true, h]

end SimpleGraph
