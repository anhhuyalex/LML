/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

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

/-- A vertex other than `v` which is reachable from `v` has a neighbour one step closer. -/
theorem Reachable.exists_adj_dist_add_one_eq (h : G.Reachable v w) (hne : v ≠ w) :
    ∃ u, G.Adj u w ∧ G.Reachable v u ∧ G.dist v u + 1 = G.dist v w := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hnil : ¬p.Nil := fun hn => hne hn.eq
  have hadj := p.adj_penultimate hnil
  have hr : G.Reachable v p.penultimate := h.trans hadj.symm.reachable
  refine ⟨p.penultimate, hadj, hr, le_antisymm ?_ ?_⟩
  · have h1 := dist_le p.dropLast
    have h2 := p.length_dropLast_add_one hnil
    omega
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have := dist_le (q.concat hadj)
    rwa [Walk.length_concat, hq] at this

/-- **A ball which is not a tree contains a small dense subgraph.** -/
theorem exists_finset_of_not_isTree_induce_edist [Finite V] [DecidableEq V] {ℓ : ℕ}
    (h : ¬(G.induce {w | G.edist v w ≤ ℓ}).IsTree) :
    ∃ S : Finset V, v ∈ S ∧ #S ≤ 2 * ℓ + 1 ∧ ∃ E : Finset (Sym2 V), #E = #S ∧
      ↑E ⊆ G.edgeSet ∧ E ⊆ S.offDiag.image (uncurry Sym2.mk) := by
  classical
  set B := {w | G.edist v w ≤ ℓ} with hB
  have hmem : ∀ w, w ∈ B ↔ G.Reachable v w ∧ G.dist v w ≤ ℓ := fun w => by
    refine ⟨fun hw => ?_, fun ⟨hr, hd⟩ => ?_⟩
    · have hr : G.Reachable v w :=
        reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top ℓ) hw)
      refine ⟨hr, ?_⟩
      change G.edist v w ≤ ℓ at hw
      rwa [← hr.coe_dist_eq_edist, Nat.cast_le] at hw
    · change G.edist v w ≤ ℓ
      rwa [← hr.coe_dist_eq_edist, Nat.cast_le]
  have hvB : v ∈ B := (hmem v).2 ⟨.rfl, by simp⟩
  -- the parent in a shortest path tree
  have hpar : ∀ w, ∃ u, w ∈ B → w ≠ v →
      G.Adj u w ∧ u ∈ B ∧ G.dist v u + 1 = G.dist v w := fun w => by
    by_cases hw : w ∈ B ∧ w ≠ v
    · obtain ⟨hr, hd⟩ := (hmem w).1 hw.1
      obtain ⟨u, hadj, hru, hdu⟩ := hr.exists_adj_dist_add_one_eq hw.2.symm
      exact ⟨u, fun _ _ => ⟨hadj, (hmem u).2 ⟨hru, by omega⟩, hdu⟩⟩
    · exact ⟨v, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose par hpar using hpar
  -- an edge of the ball outside the tree
  have hex : ∃ a ∈ B, ∃ b ∈ B, G.Adj a b ∧
      ∀ w ∈ B, w ≠ v → s(w, par w) ≠ s(a, b) := by
    by_contra hcon
    push Not at hcon
    refine h ?_
    have hcard : ∀ n (w : V) (hw : w ∈ B), G.dist v w = n →
        (G.induce B).Reachable ⟨w, hw⟩ ⟨v, hvB⟩ := by
      intro n
      induction n with
      | zero =>
        intro w hw h0
        obtain rfl : v = w := ((hmem w).1 hw).1.dist_eq_zero_iff.1 h0
        exact .rfl
      | succ n ih =>
        intro w hw hn
        have hne : w ≠ v := by
          rintro rfl
          simp at hn
        obtain ⟨hadj, huB, hd⟩ := hpar w hw hne
        have : (G.induce B).Adj ⟨w, hw⟩ ⟨par w, huB⟩ := hadj.symm
        exact this.reachable.trans (ih _ huB (by omega))
    have hconn : (G.induce B).Connected :=
      (connected_iff_exists_forall_reachable _).2
        ⟨⟨v, hvB⟩, fun w => (hcard _ w.val w.property rfl).symm⟩
    refine isTree_iff_connected_and_card.2
      ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
    have : Fintype V := Fintype.ofFinite V
    -- every edge of the ball joins a vertex to its parent
    have hsub : (Subtype.val : B → V) '' Set.univ = B := by simp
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
    rw [card_erase_of_mem (Set.mem_toFinset.2 hvB), Set.toFinset_card,
      ← Nat.card_eq_fintype_card] at h2
    have h3 : 0 < Nat.card B := Nat.card_pos_iff.2 ⟨⟨⟨v, hvB⟩⟩, inferInstance⟩
    rw [Nat.card_coe_set_eq]
    omega
  obtain ⟨a, ha, b, hb, hab, hout⟩ := hex
  -- the ancestors of a vertex of the ball
  have hanc : ∀ x ∈ B, ∀ i ≤ G.dist v x,
      par^[i] x ∈ B ∧ G.dist v (par^[i] x) = G.dist v x - i := fun x hx i => by
    induction i with
    | zero => exact fun _ => ⟨hx, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hne : par^[i] x ≠ v := fun e => by
        rw [e, dist_self] at h2
        omega
      obtain ⟨-, h3, h4⟩ := hpar _ h1 hne
      rw [iterate_succ_apply']
      exact ⟨h3, by omega⟩
  have hroot : ∀ x ∈ B, par^[G.dist v x] x = v := fun x hx => by
    obtain ⟨h1, h2⟩ := hanc x hx _ le_rfl
    exact (((hmem _).1 h1).1.dist_eq_zero_iff.1 (by omega)).symm
  set A := fun x => (range (G.dist v x + 1)).image fun i => par^[i] x with hA
  have hself : ∀ x, x ∈ A x := fun x => mem_image.2 ⟨0, mem_range.2 (Nat.succ_pos _), rfl⟩
  have hvA : ∀ x ∈ B, v ∈ A x := fun x hx =>
    mem_image.2 ⟨_, mem_range.2 (Nat.lt_succ_self _), hroot x hx⟩
  have hAB : ∀ x ∈ B, ∀ y ∈ A x, y ∈ B := fun x hx y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact (hanc x hx i (Nat.lt_succ_iff.1 (mem_range.1 hi))).1
  have hclosed : ∀ x ∈ B, ∀ y ∈ A x, y ≠ v → par y ∈ A x := fun x hx y hy hyv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have : i ≠ G.dist v x := fun e => hyv (e ▸ hroot x hx)
    exact mem_image.2 ⟨i + 1, mem_range.2 (by omega), iterate_succ_apply' ..⟩
  set S := A a ∪ A b with hS
  have hvS : v ∈ S := mem_union_left _ (hvA a ha)
  have hSB : ∀ y ∈ S, y ∈ B := fun y hy =>
    (mem_union.1 hy).elim (hAB a ha y) (hAB b hb y)
  have hSpar : ∀ y ∈ S, y ≠ v → par y ∈ S := fun y hy hyv =>
    (mem_union.1 hy).elim (fun h => mem_union_left _ (hclosed a ha y h hyv))
      fun h => mem_union_right _ (hclosed b hb y h hyv)
  have hAcard : ∀ x ∈ B, #(A x) ≤ ℓ + 1 := fun x hx =>
    card_image_le.trans (by rw [card_range]; exact Nat.succ_le_succ ((hmem x).1 hx).2)
  refine ⟨S, hvS, ?_, ?_⟩
  · have h1 : #S + #(A a ∩ A b) = #(A a) + #(A b) := card_union_add_card_inter _ _
    have h2 : 0 < #(A a ∩ A b) := card_pos.2 ⟨v, mem_inter.2 ⟨hvA a ha, hvA b hb⟩⟩
    have := hAcard a ha
    have := hAcard b hb
    omega
  set T := (S.erase v).image fun w => s(w, par w) with hT
  have hinj : Set.InjOn (fun w => s(w, par w)) (S.erase v) := fun x hx y hy hxy => by
    have hx' := mem_erase.1 hx
    have hy' := mem_erase.1 hy
    rcases Sym2.eq_iff.1 hxy with h | ⟨h1, h2⟩
    · exact h.1
    have h3 := (hpar x (hSB x hx'.2) hx'.1).2.2
    have h4 := (hpar y (hSB y hy'.2) hy'.1).2.2
    rw [h2] at h3
    rw [← h1] at h4
    omega
  have hnot : s(a, b) ∉ T := fun hm => by
    obtain ⟨w, hw, hwe⟩ := mem_image.1 hm
    have hw' := mem_erase.1 hw
    exact hout w (hSB w hw'.2) hw'.1 hwe
  have hoff : ∀ x y, x ∈ S → y ∈ S → G.Adj x y →
      s(x, y) ∈ S.offDiag.image (uncurry Sym2.mk) := fun x y hx hy hxy =>
    mem_image.2 ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy.ne⟩, rfl⟩
  have hTadj : ∀ e ∈ T, e ∈ G.edgeSet ∧ e ∈ S.offDiag.image (uncurry Sym2.mk) := fun e he => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    have hw' := mem_erase.1 hw
    have hadj := (hpar w (hSB w hw'.2) hw'.1).1.symm
    exact ⟨hadj, hoff _ _ hw'.2 (hSpar w hw'.2 hw'.1) hadj⟩
  refine ⟨insert s(a, b) T, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnot, hT, card_image_of_injOn hinj, card_erase_add_one hvS]
  · rw [coe_insert, Set.insert_subset_iff]
    exact ⟨hab, fun e he => (hTadj e he).1⟩
  · exact insert_subset (hoff _ _ (mem_union_left _ (hself a)) (mem_union_right _ (hself b)) hab)
      fun e he => (hTadj e he).2

end SimpleGraph
