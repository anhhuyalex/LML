/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Balls which are not trees

If the ball of radius `ℓ` around a vertex `v` is not a tree, then there is a set `S ∋ v` of at
most `2 ℓ + 1` vertices spanning at least `|S|` edges: the shortest paths to the two ends of an
edge outside a shortest path tree, together with that edge. This is what makes sparse random
graphs locally tree-like.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {v w : V}

/-- Membership in a ball, in terms of the distance in `ℕ`. -/
private theorem mem_ball_iff {ℓ : ℕ} : w ∈ {w | G.edist v w ≤ ℓ} ↔
    G.Reachable v w ∧ G.dist v w ≤ ℓ := by
  rw [Set.mem_ofPred_eq]
  refine ⟨fun hw => ?_, fun ⟨hr, hd⟩ => ?_⟩
  · have hr : G.Reachable v w :=
      reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top ℓ) hw)
    exact ⟨hr, by rwa [← hr.coe_dist_eq_edist, Nat.cast_le] at hw⟩
  · rwa [← hr.coe_dist_eq_edist, Nat.cast_le]

/-- The parent function of a shortest path tree with root `v`. -/
private theorem exists_parent (G : SimpleGraph V) (v : V) : ∃ par : V → V, ∀ w,
    G.Reachable v w → w ≠ v → G.Adj (par w) w ∧ G.dist v (par w) + 1 = G.dist v w := by
  have h : ∀ w, ∃ u, G.Reachable v w → w ≠ v → G.Adj u w ∧ G.dist v u + 1 = G.dist v w :=
    fun w => by
      by_cases hw : G.Reachable v w ∧ w ≠ v
      · obtain ⟨u, hu⟩ := exists_adj_dist_add_one_eq (hw.1.dist_eq_zero_iff.not.2 hw.2.symm)
        exact ⟨u, fun _ _ => hu⟩
      · exact ⟨v, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose par hpar using h
  exact ⟨par, hpar⟩

variable {par : V → V}
  (hpar : ∀ w, G.Reachable v w → w ≠ v → G.Adj (par w) w ∧ G.dist v (par w) + 1 = G.dist v w)
include hpar

/-- A ball is connected: every vertex is joined to the center by its ancestors. -/
private theorem connected_induce_ball (ℓ : ℕ) : (G.induce {w | G.edist v w ≤ ℓ}).Connected := by
  have hv : v ∈ {w | G.edist v w ≤ ℓ} := mem_ball_iff.2 ⟨.rfl, by simp⟩
  have key : ∀ n (w : V) (hw : w ∈ {w | G.edist v w ≤ ℓ}), G.dist v w = n →
      (G.induce {w | G.edist v w ≤ ℓ}).Reachable ⟨w, hw⟩ ⟨v, hv⟩ := by
    intro n
    induction n with
    | zero =>
      intro w hw h0
      obtain rfl : v = w := (mem_ball_iff.1 hw).1.dist_eq_zero_iff.1 h0
      exact .rfl
    | succ n ih =>
      intro w hw hn
      obtain ⟨hr, hd⟩ := mem_ball_iff.1 hw
      have hne : w ≠ v := by
        rintro rfl
        simp at hn
      obtain ⟨hadj, hd'⟩ := hpar w hr hne
      have hu : par w ∈ {w | G.edist v w ≤ ℓ} :=
        mem_ball_iff.2 ⟨hr.trans hadj.symm.reachable, by omega⟩
      have : (G.induce {w | G.edist v w ≤ ℓ}).Adj ⟨w, hw⟩ ⟨par w, hu⟩ := hadj.symm
      exact this.reachable.trans (ih _ hu (by omega))
  exact (connected_iff_exists_forall_reachable _).2
    ⟨⟨v, hv⟩, fun w => (key _ w.val w.property rfl).symm⟩

/-- A ball which is not a tree has an edge which does not join a vertex to its parent. -/
private theorem exists_adj_ne_parent_edge [Finite V] {ℓ : ℕ}
    (h : ¬(G.induce {w | G.edist v w ≤ ℓ}).IsTree) :
    ∃ a ∈ {w | G.edist v w ≤ ℓ}, ∃ b ∈ {w | G.edist v w ≤ ℓ}, G.Adj a b ∧
      ∀ w ∈ {w | G.edist v w ≤ ℓ}, w ≠ v → s(w, par w) ≠ s(a, b) := by
  classical
  by_contra hcon
  push Not at hcon
  refine h ?_
  have hconn := connected_induce_ball hpar ℓ
  have hv : v ∈ {w | G.edist v w ≤ ℓ} := mem_ball_iff.2 ⟨.rfl, by simp⟩
  set B := {w | G.edist v w ≤ ℓ}
  refine isTree_iff_connected_and_card.2
    ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have : Fintype V := Fintype.ofFinite V
  have hE : Sym2.map (Subtype.val : B → V) '' (G.induce B).edgeSet ⊆
      ↑((B.toFinset.erase v).image fun w => s(w, par w)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e with
    | _ a b =>
      obtain ⟨w, hwB, hwv, hw⟩ := hcon a.val a.property b.val b.property he
      exact mem_coe.2 (mem_image.2 ⟨w, mem_erase.2 ⟨hwv, Set.mem_toFinset.2 hwB⟩, hw⟩)
  have h1 := Set.ncard_le_ncard hE (finite_toSet _)
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    Set.ncard_coe_finset] at h1
  have h2 := h1.trans card_image_le
  rw [card_erase_of_mem (Set.mem_toFinset.2 hv), Set.toFinset_card,
    ← Nat.card_eq_fintype_card] at h2
  have h3 : 0 < Nat.card B := Nat.card_pos_iff.2 ⟨⟨⟨v, hv⟩⟩, inferInstance⟩
  rw [Nat.card_coe_set_eq]
  omega

/-- The set of the ancestors of a vertex `x`: it contains `x` and the root, it has at most
`dist v x + 1` elements, and it is closed under taking parents. -/
private theorem exists_ancestors {x : V} (hx : G.Reachable v x) :
    ∃ A : Finset V, x ∈ A ∧ v ∈ A ∧ #A ≤ G.dist v x + 1 ∧
      ∀ y ∈ A, G.Reachable v y ∧ G.dist v y ≤ G.dist v x ∧ (y ≠ v → par y ∈ A) := by
  classical
  induction hn : G.dist v x generalizing x with
  | zero =>
    obtain rfl : v = x := hx.dist_eq_zero_iff.1 hn
    exact ⟨{v}, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    have hne : x ≠ v := by
      rintro rfl
      simp at hn
    obtain ⟨hadj, hd⟩ := hpar x hx hne
    obtain ⟨A, h1, h2, h3, h4⟩ := ih (hx.trans hadj.symm.reachable) (by omega)
    refine ⟨insert x A, mem_insert_self _ _, mem_insert_of_mem h2,
      (card_insert_le _ _).trans (by omega), fun y hy => ?_⟩
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨hx, hn.le, fun _ => mem_insert_of_mem h1⟩
    · obtain ⟨h5, h6, h7⟩ := h4 y hy
      exact ⟨h5, by omega, fun hyv => mem_insert_of_mem (h7 hyv)⟩

/-- A set of vertices which contains the root and is closed under taking parents, together with
an edge which joins no vertex to its parent, spans as many edges as it has vertices. -/
private theorem exists_edges_of_closed [DecidableEq V] {S : Finset V} (hvS : v ∈ S)
    (hS : ∀ y ∈ S, G.Reachable v y ∧ (y ≠ v → par y ∈ S)) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : G.Adj a b) (hout : ∀ w ∈ S, w ≠ v → s(w, par w) ≠ s(a, b)) :
    ∃ E : Finset (Sym2 V), #E = #S ∧
      ↑E ⊆ G.edgeSet ∧ E ⊆ S.offDiag.image (uncurry Sym2.mk) := by
  set T := (S.erase v).image fun w => s(w, par w) with hT
  have hinj : Set.InjOn (fun w => s(w, par w)) (S.erase v) := fun x hx y hy hxy => by
    have hx' := mem_erase.1 hx
    have hy' := mem_erase.1 hy
    rcases Sym2.eq_iff.1 hxy with h | ⟨h1, h2⟩
    · exact h.1
    have h3 := (hpar x (hS x hx'.2).1 hx'.1).2
    have h4 := (hpar y (hS y hy'.2).1 hy'.1).2
    rw [h2] at h3
    rw [← h1] at h4
    omega
  have hnot : s(a, b) ∉ T := fun hm => by
    obtain ⟨w, hw, hwe⟩ := mem_image.1 hm
    exact hout w (mem_erase.1 hw).2 (mem_erase.1 hw).1 hwe
  have hoff : ∀ x y, x ∈ S → y ∈ S → G.Adj x y →
      s(x, y) ∈ S.offDiag.image (uncurry Sym2.mk) := fun x y hx hy hxy =>
    mem_image.2 ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy.ne⟩, rfl⟩
  have hTadj : ∀ e ∈ T, e ∈ G.edgeSet ∧ e ∈ S.offDiag.image (uncurry Sym2.mk) := fun e he => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    obtain ⟨hwv, hwS⟩ := mem_erase.1 hw
    have hadj := (hpar w (hS w hwS).1 hwv).1.symm
    exact ⟨hadj, hoff _ _ hwS ((hS w hwS).2 hwv) hadj⟩
  refine ⟨insert s(a, b) T, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnot, hT, card_image_of_injOn hinj, card_erase_add_one hvS]
  · rw [coe_insert, Set.insert_subset_iff]
    exact ⟨hab, fun e he => (hTadj e he).1⟩
  · exact insert_subset (hoff _ _ ha hb hab) fun e he => (hTadj e he).2

omit hpar in
/-- **A ball which is not a tree contains a small dense subgraph.** -/
theorem exists_finset_of_not_isTree_induce_edist [Finite V] [DecidableEq V] {ℓ : ℕ}
    (h : ¬(G.induce {w | G.edist v w ≤ ℓ}).IsTree) :
    ∃ S : Finset V, v ∈ S ∧ #S ≤ 2 * ℓ + 1 ∧ ∃ E : Finset (Sym2 V), #E = #S ∧
      ↑E ⊆ G.edgeSet ∧ E ⊆ S.offDiag.image (uncurry Sym2.mk) := by
  obtain ⟨par, hpar⟩ := exists_parent G v
  obtain ⟨a, ha, b, hb, hab, hout⟩ := exists_adj_ne_parent_edge hpar h
  obtain ⟨har, had⟩ := mem_ball_iff.1 ha
  obtain ⟨hbr, hbd⟩ := mem_ball_iff.1 hb
  obtain ⟨A, haA, hvA, hAcard, hA⟩ := exists_ancestors hpar har
  obtain ⟨A', hbA', hvA', hAcard', hA'⟩ := exists_ancestors hpar hbr
  have hS : ∀ y ∈ A ∪ A', G.Reachable v y ∧ G.dist v y ≤ ℓ ∧ (y ≠ v → par y ∈ A ∪ A') :=
    fun y hy => (mem_union.1 hy).elim
      (fun hy => ⟨(hA y hy).1, (hA y hy).2.1.trans had,
        fun hyv => mem_union_left _ ((hA y hy).2.2 hyv)⟩)
      fun hy => ⟨(hA' y hy).1, (hA' y hy).2.1.trans hbd,
        fun hyv => mem_union_right _ ((hA' y hy).2.2 hyv)⟩
  refine ⟨A ∪ A', mem_union_left _ hvA, ?_, exists_edges_of_closed hpar (mem_union_left _ hvA)
    (fun y hy => ⟨(hS y hy).1, (hS y hy).2.2⟩) (mem_union_left _ haA) (mem_union_right _ hbA') hab
    fun w hw => hout w (mem_ball_iff.2 ⟨(hS w hw).1, (hS w hw).2.1⟩)⟩
  have h1 : #(A ∪ A') + #(A ∩ A') = #A + #A' := card_union_add_card_inter _ _
  have h2 : 0 < #(A ∩ A') := card_pos.2 ⟨v, mem_inter.2 ⟨hvA, hvA'⟩⟩
  omega

end SimpleGraph
