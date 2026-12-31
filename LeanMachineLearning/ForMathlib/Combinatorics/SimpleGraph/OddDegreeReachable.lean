/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Sym.Card
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# Edge sets with two vertices of odd degree

A set `F` of edges has a subset whose vertices of odd degree are exactly `u` and `v` if and only if
`u` and `v` are joined by edges of `F`. In the random current representation this turns the
existence of a sub-current with sources `{u, v}` into the event that `u` and `v` are connected.

## Main results

* `SimpleGraph.exists_subset_odd_card_filter_iff_reachable`.

## References

* A. Schrijver, *Combinatorial Optimization*, Springer (2003), Chapter 29 (`T`-joins).
* M. Aizenman, *Geometric analysis of `φ⁴` fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- If the vertices of odd degree of `s` are `u` and `v`, then they are joined in `s`: otherwise
the edges of the component of `u` would have exactly one vertex of odd degree. -/
private lemma reachable_of_odd_iff {s : Finset (Sym2 V)} (hs : ∀ e ∈ s, ¬e.IsDiag) {u v : V}
    (hodd : ∀ x, Odd #{e ∈ s | x ∈ e} ↔ x = u ∨ x = v) :
    (fromEdgeSet (s : Set (Sym2 V))).Reachable u v := by
  classical
  set H := fromEdgeSet (s : Set (Sym2 V)) with hH
  by_contra hreach
  set t := {e ∈ s | ∀ x ∈ e, H.Reachable u x} with ht
  set S := t.biUnion Sym2.toFinset with hS
  have hcount {x : V} (hx : H.Reachable u x) : #{e ∈ t | x ∈ e} = #{e ∈ s | x ∈ e} := by
    refine congrArg card (Finset.ext fun e ↦ ?_)
    simp only [ht, mem_filter, and_assoc]
    refine and_congr_right fun he ↦ and_iff_right_of_imp fun hxe y hye ↦ ?_
    rcases eq_or_ne x y with rfl | hxy
    · exact hx
    have hexy : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).1 ⟨hxe, hye⟩
    refine hx.trans (Adj.reachable ?_)
    rw [hH, fromEdgeSet_adj]
    exact ⟨hexy ▸ he, hxy⟩
  have hreachS {x : V} (hx : x ∈ S) : H.Reachable u x := by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
    exact (mem_filter.1 he).2 x (Sym2.mem_toFinset.1 hxe)
  have hsum : ∑ x ∈ S, #{e ∈ t | x ∈ e} = 2 * #t := by
    have hswap : ∑ x ∈ S, #{e ∈ t | x ∈ e} = ∑ e ∈ t, #{x ∈ S | x ∈ e} :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun (x : V) (e : Sym2 V) ↦ x ∈ e
    rw [hswap, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he ↦ ?_
    rw [← Sym2.card_toFinset_of_not_isDiag e (hs e (mem_filter.1 he).1)]
    refine congrArg card (Finset.ext fun x ↦ ?_)
    rw [mem_filter, Sym2.mem_toFinset, and_iff_right_of_imp]
    exact fun hxe ↦ mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hxe⟩
  have huS : u ∈ S := by
    have h := (hodd u).2 (.inl rfl)
    rw [← hcount (Reachable.refl u)] at h
    obtain ⟨e, he⟩ := card_pos.1 h.pos
    obtain ⟨het, hue⟩ := mem_filter.1 he
    exact mem_biUnion.2 ⟨e, het, Sym2.mem_toFinset.2 hue⟩
  have heven := (even_sum_iff_even_card_odd (s := S) fun x ↦ #{e ∈ t | x ∈ e}).1
    (hsum ▸ even_two_mul _)
  rw [card_eq_one.2 ⟨u, Finset.ext fun x ↦ ?_⟩] at heven
  · exact Nat.not_even_one heven
  rw [mem_filter, mem_singleton]
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨huS, ?_⟩⟩
  · rw [hcount (hreachS hx), hodd] at h
    exact h.resolve_right fun hv ↦ hreach (hv ▸ hreachS hx)
  · rw [hcount (Reachable.refl u)]
    exact (hodd u).2 (.inl rfl)

/-- **Sub-edge-sets with two odd vertices**: a set `F` of non-diagonal edges has a subset whose
vertices of odd degree are exactly `u ≠ v` if and only if `u` and `v` are joined in `F`. -/
theorem exists_subset_odd_card_filter_iff_reachable {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬e.IsDiag) {u v : V} (huv : u ≠ v) :
    (∃ s ⊆ F, ∀ x, Odd #{e ∈ s | x ∈ e} ↔ x = u ∨ x = v) ↔
      (fromEdgeSet (F : Set (Sym2 V))).Reachable u v := by
  classical
  constructor
  · rintro ⟨s, hsF, hodd⟩
    exact (reachable_of_odd_iff (fun e he ↦ hF e (hsF he)) hodd).mono
      (fromEdgeSet_mono (coe_subset.2 hsF))
  intro h
  obtain ⟨p, hp⟩ := h.exists_isPath
  refine ⟨p.edges.toFinset, fun e he ↦ ?_, fun x ↦ ?_⟩
  · have := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [edgeSet_fromEdgeSet] at this
    exact this.1
  have hcard : #{e ∈ p.edges.toFinset | x ∈ e} = p.edges.countP fun e ↦ x ∈ e := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _)]
    exact congrArg card (Finset.ext fun e ↦ by simp)
  rw [hcard, ← Nat.not_even_iff_odd, hp.isTrail.even_countP_edges_iff]
  tauto

end SimpleGraph
