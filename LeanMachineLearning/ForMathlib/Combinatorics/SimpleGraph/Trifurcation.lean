/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Trifurcation points of a finite graph

A vertex `t` is a trifurcation point for a set `B` of boundary vertices if it is joined to three of
them which are no longer joined to each other once the edges at `t` are removed. A finite graph has
at most as many trifurcation points as boundary vertices. This is the combinatorial step of the
argument of Burton and Keane for the uniqueness of the infinite cluster.

## Main results

* `SimpleGraph.card_trifurcation_blocks_le`: the same bound for disjoint connected blocks in place
  of vertices.
* `SimpleGraph.Walk.IsPath.exists_two_edges_of_mem_support`: an interior vertex of a path has two
  distinct neighbours on it.
* `SimpleGraph.IsAcyclic.card_three_le_degree_le`: a finite forest has at most as many vertices of
  degree at least three as of degree one.
* `SimpleGraph.card_trifurcation_le`: a finite graph has at most `|B|` trifurcation points.

## References

* R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501-505.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- **A finite forest has at most as many branching vertices as leaves**: the number of vertices of
degree at least `3` is at most the number of vertices of degree `1`. -/
theorem IsAcyclic.card_three_le_degree_le [Fintype V] {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : F.IsAcyclic) : #{v | 3 ≤ F.degree v} ≤ #{v | F.degree v = 1} := by
  classical
  have hedge : F.edgeSet.ncard = #F.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have := Fintype.ofFinite F.ConnectedComponent
  have hiso : #{v | F.degree v = 0} ≤ Nat.card F.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    refine card_le_card_of_injOn F.connectedComponentMk (fun _ _ ↦ mem_univ _)
      fun v hv w _ h ↦ ?_
    have hv0 : F.degree v = 0 := (mem_filter.1 hv).2
    obtain ⟨p⟩ := ConnectedComponent.exact h
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd ((F.degree_pos_iff_exists_adj v).2 ⟨_, hadj⟩) (by omega)
  have hsum := F.sum_degrees_eq_twice_card_edges
  have hforest := hF.ncard_edgeSet_add_card_connectedComponent
  rw [hedge, Nat.card_eq_fintype_card (α := V)] at hforest
  have hpoint : ∑ v, (2 + if 3 ≤ F.degree v then 1 else 0) ≤
      ∑ v, (F.degree v + (if F.degree v = 1 then 1 else 0) +
        if F.degree v = 0 then 2 else 0) := by
    refine sum_le_sum fun v _ ↦ ?_
    split_ifs <;> omega
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_boole, Nat.cast_id,
    sum_ite] at hpoint
  omega

/-- A vertex inside a path, different from both ends, has two distinct neighbours on it. -/
theorem Walk.IsPath.exists_two_edges_of_mem_support {G : SimpleGraph V} {b b' v : V}
    {p : G.Walk b b'} (hp : p.IsPath) (hv : v ∈ p.support) (hb : v ≠ b) (hb' : v ≠ b') :
    ∃ u w, u ≠ w ∧ s(v, u) ∈ p.edges ∧ s(v, w) ∈ p.edges := by
  classical
  set q := (p.takeUntil v hv).reverse with hq
  set r := p.dropUntil v hv with hr
  have hqn : ¬q.Nil := fun h ↦ hb h.eq
  have hrn : ¬r.Nil := fun h ↦ hb' h.eq
  refine ⟨q.snd, r.snd, fun h ↦ ?_, ?_, p.edges_dropUntil_subset_edges hv
    (r.mk_start_snd_mem_edges hrn)⟩
  · have hnd := hp.support_nodup
    rw [← p.take_spec hv, Walk.support_append] at hnd
    have h1 : q.snd ∈ (p.takeUntil v hv).support := by
      have : q.snd ∈ q.support := q.getVert_mem_support 1
      rwa [hq, Walk.support_reverse, List.mem_reverse] at this
    have h2 : r.snd ∈ r.support.tail := by
      have : r.snd ∈ r.support := r.getVert_mem_support 1
      rw [← r.cons_tail_support, List.mem_cons] at this
      exact this.resolve_left (r.adj_snd hrn).ne'
    exact List.disjoint_of_nodup_append hnd h1 (h ▸ h2)
  · have := q.mk_start_snd_mem_edges hqn
    rw [hq, Walk.edges_reverse, List.mem_reverse] at this
    exact p.edges_takeUntil_subset_edges hv this

/-- A path from `t` to `b₁` and one from `t` to `b₂` share only `t` if `b₁` and `b₂` are not
joined once the edges at `t` are removed; their first steps differ. -/
private lemma isPath_append_of_not_reachable {F G : SimpleGraph V} (hle : F ≤ G) {t b₁ b₂ : V}
    {p : F.Walk t b₁} {q : F.Walk t b₂} (hp : p.IsPath) (hq : q.IsPath) (h1 : b₁ ≠ t)
    (h2 : b₂ ≠ t) (hsep : ¬(G.deleteIncidenceSet t).Reachable b₁ b₂) :
    (p.reverse.append q).IsPath ∧ p.snd ≠ q.snd := by
  classical
  have key (w : V) (hwp : w ∈ p.support) (hwq : w ∈ q.support) : w = t := by
    by_contra hw
    have hreach (b : V) (r : F.Walk t b) (hr : r.IsPath) (hwr : w ∈ r.support) :
        (G.deleteIncidenceSet t).Reachable w b := by
      have htr : t ∉ (r.dropUntil w hwr).support := fun h ↦ by
        have hnd := hr.support_nodup
        rw [← r.take_spec hwr, Walk.support_append] at hnd
        have h' : t ∈ (r.dropUntil w hwr).support.tail := by
          rw [← (r.dropUntil w hwr).cons_tail_support, List.mem_cons] at h
          exact h.resolve_left (Ne.symm hw)
        exact List.disjoint_of_nodup_append hnd (Walk.start_mem_support _) h'
      refine ⟨(r.dropUntil w hwr).transfer _ fun e he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, deleteIncidenceSet_adj]
        refine ⟨hle (Walk.adj_of_mem_edges _ he), ?_, ?_⟩
        · rintro rfl
          exact htr (Walk.fst_mem_support_of_mem_edges _ he)
        · rintro rfl
          exact htr (Walk.snd_mem_support_of_mem_edges _ he)
    exact hsep ((hreach b₁ p hp hwp).symm.trans (hreach b₂ q hq hwq))
  have hpn : ¬p.Nil := fun h ↦ h1 h.eq.symm
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hp.support_nodup,
      hq.support_nodup.tail, fun w hw hw' ↦ ?_⟩
    have hwt := key w (by simpa using hw) (List.mem_of_mem_tail hw')
    have hnd := hq.support_nodup
    rw [← q.cons_tail_support, List.nodup_cons] at hnd
    exact hnd.1 (hwt ▸ hw')
  · have hadj := p.adj_snd hpn
    have hqn : ¬q.Nil := fun h ↦ h2 h.eq.symm
    exact hadj.ne (key p.snd (p.getVert_mem_support 1) (h ▸ q.getVert_mem_support 1)).symm

/-- **A finite graph has at most `|B|` trifurcation points** (Burton and Keane): if every `t ∈ T`
is joined to three vertices of `B` which are pairwise not joined once the edges at `t` are removed,
then `|T| ≤ |B|`. -/
theorem card_trifurcation_le [Finite V] (G : SimpleGraph V) (B T : Finset V)
    (hT : ∀ t ∈ T, ∃ b : Fin 3 → V, (∀ i, b i ∈ B ∧ G.Reachable t (b i) ∧ b i ≠ t) ∧
      Pairwise fun i j ↦ ¬(G.deleteIncidenceSet t).Reachable (b i) (b j)) :
    #T ≤ #B := by
  classical
  cases nonempty_fintype V
  obtain ⟨F, hle, hF, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  set H : SimpleGraph V := fromEdgeSet {e | ∃ b ∈ B, ∃ b' ∈ B, ∃ p : F.Walk b b',
    p.IsPath ∧ e ∈ p.edges} with hH
  have hHF : H ≤ F := fun u v h ↦ by
    obtain ⟨⟨b, -, b', -, p, -, he⟩, -⟩ := (fromEdgeSet_adj _).1 h
    exact p.adj_of_mem_edges he
  have hHadj {b b' u v : V} (hb : b ∈ B) (hb' : b' ∈ B) (p : F.Walk b b') (hp : p.IsPath)
      (he : s(u, v) ∈ p.edges) : H.Adj u v :=
    (fromEdgeSet_adj _).2 ⟨⟨b, hb, b', hb', p, hp, he⟩, (p.adj_of_mem_edges he).ne⟩
  have hbranch : T ⊆ ({v | 3 ≤ H.degree v} : Finset V) := fun t ht ↦ by
    obtain ⟨b, hb, hsep⟩ := hT t ht
    have hpath (i : Fin 3) : ∃ p : F.Walk t (b i), p.IsPath := by
      have h : F.Reachable t (b i) := hreach ▸ (hb i).2.1
      exact h.exists_isPath
    choose p hp using hpath
    have hpair (i j : Fin 3) (hij : i ≠ j) := isPath_append_of_not_reachable hle (hp i) (hp j)
      (hb i).2.2 (hb j).2.2 (hsep hij)
    have hadj (i : Fin 3) : H.Adj t (p i).snd := by
      obtain ⟨j, hij⟩ := exists_ne i
      refine hHadj (hb i).1 (hb j).1 _ (hpair i j hij.symm).1 ?_
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
      exact .inl ((p i).mk_start_snd_mem_edges fun h ↦ (hb i).2.2 h.eq.symm)
    have hinj : Function.Injective fun i ↦ (p i).snd := fun i j h ↦ by
      by_contra hij
      exact (hpair i j hij).2 h
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← card_neighborFinset_eq_degree]
    refine le_trans ?_ (card_le_card (s := univ.image fun i ↦ (p i).snd) fun w hw ↦ ?_)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hw
      exact (mem_neighborFinset ..).2 (hadj i)
  have hleaf : ({v | H.degree v = 1} : Finset V) ⊆ B := fun v hv ↦ by
    by_contra hvB
    obtain ⟨u, hu⟩ := card_eq_one.1
      ((card_neighborFinset_eq_degree H v).trans (mem_filter.1 hv).2)
    have hvu : H.Adj v u := (mem_neighborFinset ..).1 (hu ▸ mem_singleton_self u)
    obtain ⟨⟨b, hb, b', hb', p, hp, he⟩, -⟩ := (fromEdgeSet_adj _).1 hvu
    have hvp := p.fst_mem_support_of_mem_edges he
    obtain ⟨w₁, w₂, hne, h1, h2⟩ := hp.exists_two_edges_of_mem_support hvp
      (fun h ↦ hvB (h ▸ hb)) (fun h ↦ hvB (h ▸ hb'))
    have hsame (w : V) (hw : s(v, w) ∈ p.edges) : w = u :=
      mem_singleton.1 (hu ▸ (mem_neighborFinset ..).2 (hHadj hb hb' p hp hw))
    exact hne ((hsame w₁ h1).trans (hsame w₂ h2).symm)
  exact (card_le_card hbranch).trans
    (((hF.anti hHF).card_three_le_degree_le).trans (card_le_card hleaf))

/-- A path between blocks which avoids the block `t` lifts to a path of the graph which avoids it,
when every block is internally connected. -/
private lemma reachable_of_reachable_blocks {W : Type*} (G : SimpleGraph V) (f : V → W)
    (hconn : ∀ u v, f u = f v →
      (fromRel fun x y ↦ G.Adj x y ∧ f x = f u ∧ f y = f u).Reachable u v)
    (t : W) {u v : V} (hu : f u ≠ t)
    (h : ((fromRel fun x y ↦ ∃ u v, f u = x ∧ f v = y ∧ G.Adj u v).deleteIncidenceSet t).Reachable
      (f u) (f v)) :
    (fromRel fun x y ↦ G.Adj x y ∧ f x ≠ t ∧ f y ≠ t).Reachable u v := by
  set M := fromRel fun x y ↦ G.Adj x y ∧ f x ≠ t ∧ f y ≠ t with hM
  have hfib (a b : V) (hab : f a = f b) (ha : f a ≠ t) : M.Reachable a b := by
    refine (hconn a b hab).mono fun x y hxy ↦ ?_
    obtain ⟨hne, h⟩ := (fromRel_adj ..).1 hxy
    refine (fromRel_adj ..).2 ⟨hne, ?_⟩
    exact h.imp (fun ⟨hxy, hx, hy⟩ ↦ ⟨hxy, hx ▸ ha, hy ▸ ha⟩)
      fun ⟨hxy, hy, hx⟩ ↦ ⟨hxy, hy ▸ ha, hx ▸ ha⟩
  rw [reachable_iff_reflTransGen] at h
  generalize hc : f u = c at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing u with
  | refl => exact hfib u v hc hu
  | head hstep _ ih =>
    rw [deleteIncidenceSet_adj] at hstep
    obtain ⟨⟨-, hex⟩, -, hbt⟩ := hstep
    obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y, f x = _ ∧ f y = _ ∧ G.Adj x y := by
      rcases hex with h | ⟨x, y, hx, hy, hxy⟩
      · exact h
      · exact ⟨y, x, hy, hx, hxy.symm⟩
    have hxt : f x ≠ t := by rwa [hx, ← hc]
    have hyt : f y ≠ t := by rwa [hy]
    exact (hfib u x (hc.trans hx.symm) hu).trans
      ((show M.Adj x y from ⟨hxy.ne, .inl ⟨hxy, hxt, hyt⟩⟩).reachable.trans (ih hyt hy))

/-- **Trifurcation blocks** (Burton and Keane). Let the vertices be grouped by `f` into blocks,
each internally connected. If every block `t ∈ T` is joined to three vertices of `B` outside it,
which are pairwise not joined once all edges at the block are removed, then `|T| ≤ |B|`. -/
theorem card_trifurcation_blocks_le [Finite V] {W : Type*} (G : SimpleGraph V) (f : V → W)
    (B : Finset V) (T : Finset W)
    (hconn : ∀ u v, f u = f v →
      (fromRel fun x y ↦ G.Adj x y ∧ f x = f u ∧ f y = f u).Reachable u v)
    (hT : ∀ t ∈ T, (∃ v, f v = t) ∧ ∃ b : Fin 3 → V,
      (∀ i, b i ∈ B ∧ f (b i) ≠ t ∧ ∃ v, f v = t ∧ G.Reachable v (b i)) ∧
      Pairwise fun i j ↦ ¬(fromRel fun x y ↦ G.Adj x y ∧ f x ≠ t ∧ f y ≠ t).Reachable
        (b i) (b j)) :
    #T ≤ #B := by
  classical
  cases nonempty_fintype V
  set H : SimpleGraph W := (fromRel fun x y ↦ ∃ u v, f u = x ∧ f v = y ∧ G.Adj u v) with hH
  have hHadj {u v : V} (h : G.Adj u v) (hne : f u ≠ f v) : H.Adj (f u) (f v) :=
    ⟨hne, .inl ⟨u, v, rfl, rfl, h⟩⟩
  set S : Finset W := univ.image f with hS
  have hfS (v : V) : f v ∈ S := mem_image_of_mem f (mem_univ v)
  have hHS {x y : W} (h : H.Adj x y) : x ∈ S ∧ y ∈ S := by
    obtain ⟨-, ⟨u, v, rfl, rfl, -⟩ | ⟨u, v, rfl, rfl, -⟩⟩ := h <;> exact ⟨hfS _, hfS _⟩
  have hTS : T ⊆ S := fun t ht ↦ by
    obtain ⟨v, rfl⟩ := (hT t ht).1
    exact hfS v
  set K : SimpleGraph S := H.comap Subtype.val with hK
  set g : V → S := fun v ↦ ⟨f v, hfS v⟩ with hg
  refine le_trans ?_ (card_image_le (s := B) (f := g))
  refine le_trans ?_ (card_trifurcation_le K (B.image g) (T.subtype (· ∈ S)) fun t ht ↦ ?_)
  · rw [card_subtype, filter_true_of_mem hTS]
  have htT : t.val ∈ T := mem_subtype.1 ht
  obtain ⟨-, b, hb, hsep⟩ := hT t.val htT
  refine ⟨g ∘ b, fun i ↦ ?_, fun i j hij h ↦ hsep hij ?_⟩
  · obtain ⟨hbB, hbt, v, hv, hreach⟩ := hb i
    refine ⟨mem_image_of_mem g hbB, ?_, fun h ↦ hbt (congrArg Subtype.val h)⟩
    have hgv : g v = t := Subtype.ext hv
    rw [← hgv, reachable_iff_reflTransGen]
    rw [reachable_iff_reflTransGen] at hreach
    refine Relation.ReflTransGen.lift' g (fun a c hac ↦ ?_) _ _ hreach
    change Relation.ReflTransGen _ (g a) (g c)
    obtain heq | hne := eq_or_ne (f a) (f c)
    · rw [show g a = g c from Subtype.ext heq]
    · exact .single (hHadj hac hne)
  · have hbi : f (b i) ≠ t.val := (hb i).2.1
    refine reachable_of_reachable_blocks G f hconn t.val hbi ?_
    let φ : K.deleteIncidenceSet t →g H.deleteIncidenceSet t.val :=
      ⟨Subtype.val, fun {x y} hxy ↦ by
        rw [deleteIncidenceSet_adj] at hxy ⊢
        exact ⟨hxy.1, fun h ↦ hxy.2.1 (Subtype.ext h), fun h ↦ hxy.2.2 (Subtype.ext h)⟩⟩
    exact h.map φ

end SimpleGraph
