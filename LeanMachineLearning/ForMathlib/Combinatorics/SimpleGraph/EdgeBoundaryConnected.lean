/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Minimal edge cuts are connected through any generating set of cycles

Let `B` be a family of edge sets (cycles, such as the plaquettes of a lattice) such that every
edge set meeting each member of `B` evenly is an edge boundary. Then the edge boundary of a set `S`
with `S` and its complement connected is connected for the relation "lie in a common member of
`B`". This is the input of Peierls's contour counting.

## Main results

* `SimpleGraph.eq_edgeBoundary_of_subset`: a nonempty edge boundary inside the boundary of `S`
  equals it, when `S` and `Sᶜ` are connected.
* `SimpleGraph.eq_of_closed_subset_edgeBoundary`: connectivity of minimal cuts.

## References

* Á. Timár, *Boundary-connectivity via graph theory*, Proc. Amer. Math. Soc. 141 (2013), 475–480.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges of `G` joining vertices where `f : V → Bool` takes different values. -/
local notation "∂ " f:max => (G.edgeFinset.filter fun e ↦ ¬Sym2.IsDiag (Sym2.map f e))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- If two vertices are joined by a walk inside `{x | p x}` none of whose edges is cut by `g`,
then `g` takes the same value at both. -/
private lemma eq_of_reachable_induce {g : V → Bool} {p : V → Prop}
    (h : ∀ u v, p u → p v → G.Adj u v → g u = g v) {u v : {x // p x}}
    (huv : (G.induce {x | p x}).Reachable u v) : g u = g v := by
  obtain ⟨w⟩ := huv
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih => exact (h a b a.property b.property hab).trans ih

omit [DecidableEq V] in
/-- **Minimality of the boundary.** If `f` separates two connected classes (the set where `f` is
true and the set where it is false), then a nonempty boundary `∂ g` contained in `∂ f` is all of
`∂ f`. -/
theorem eq_edgeBoundary_of_subset {f g : V → Bool}
    (ht : (G.induce {x | f x = true}).Preconnected)
    (hf : (G.induce {x | f x = false}).Preconnected) (hsub : ∂ g ⊆ ∂ f) (hne : (∂ g).Nonempty) :
    ∂ g = ∂ f := by
  have hsame (b : Bool) (u v : V) (hu : f u = b) (hv : f v = b) : g u = g v := by
    have h (x y : V) (hx : f x = b) (hy : f y = b) (hxy : G.Adj x y) : g x = g y := by
      by_contra hg
      have : s(x, y) ∈ ∂ g := by simp [hxy, hg]
      have := hsub this
      simp [hx, hy] at this
    cases b
    · exact G.eq_of_reachable_induce h (hf ⟨u, hu⟩ ⟨v, hv⟩)
    · exact G.eq_of_reachable_induce h (ht ⟨u, hu⟩ ⟨v, hv⟩)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff] at he
    have hfab : f a ≠ f b := fun h ↦ he.2 (hsame (f a) a b rfl h.symm)
    have key (x : V) : g x = if f x = f a then g a else g b := by
      split_ifs with h
      · exact hsame (f a) x a h rfl
      · exact hsame (f b) x b (by revert h hfab; cases f x <;> cases f a <;> cases f b <;> simp)
          rfl
    refine Finset.ext fun d ↦ ?_
    induction d using Sym2.ind with
    | _ x y =>
      simp only [mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff, key x, key y]
      refine and_congr_right fun _ ↦ not_congr ?_
      have hg : g a ≠ g b := he.2
      revert hfab hg
      cases f x <;> cases f y <;> cases f a <;> cases f b <;> cases g a <;> cases g b <;> simp

/-- **Minimal cuts are connected through a generating family of cycles.** Suppose every member of
`B` meets every edge boundary evenly, and every set of edges meeting each member of `B` evenly is
an edge boundary. Let `S = {f = true}` and its complement be connected. Then a nonempty set `F` of
boundary edges closed under "lying in a common member of `B`" is the whole boundary. -/
theorem eq_of_closed_subset_edgeBoundary {B : Set (Finset (Sym2 V))}
    (hcycle : ∀ b ∈ B, ∀ g : V → Bool, Even (b ∩ ∂ g).card)
    (hexact : ∀ F ⊆ G.edgeFinset, (∀ b ∈ B, Even (b ∩ F).card) → ∃ g : V → Bool, F = ∂ g)
    {f : V → Bool} (ht : (G.induce {x | f x = true}).Preconnected)
    (hf : (G.induce {x | f x = false}).Preconnected) {F : Finset (Sym2 V)} (hF : F ⊆ ∂ f)
    (hne : F.Nonempty) (hclosed : ∀ b ∈ B, ∀ e ∈ F, ∀ d ∈ ∂ f, e ∈ b → d ∈ b → d ∈ F) :
    F = ∂ f := by
  obtain ⟨g, rfl⟩ := hexact F (hF.trans (filter_subset _ _)) fun b hb ↦ by
    rcases (b ∩ F).eq_empty_or_nonempty with h | ⟨e, he⟩
    · simp [h]
    obtain ⟨heb, heF⟩ := mem_inter.1 he
    have : b ∩ F = b ∩ ∂ f := by
      refine Subset.antisymm (inter_subset_inter_left hF) fun d hd ↦ ?_
      obtain ⟨hdb, hdf⟩ := mem_inter.1 hd
      exact mem_inter.2 ⟨hdb, hclosed b hb e heF d hdf heb hdb⟩
    rw [this]
    exact hcycle b hb f
  exact G.eq_edgeBoundary_of_subset ht hf hF hne

end SimpleGraph
