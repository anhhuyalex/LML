/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finset.Sym

/-!
# Branches of a forest, and message passing on it

`G.branch i j` is the set of vertices connected to `i` once the edge `ij` is deleted. In a forest,
the branch at `i` seen from `j` is `i` together with the disjoint branches at its other
neighbours `k`, seen from `i`. This recursion is what makes message passing exact: on a forest any
update rule in which the message `i → j` is computed from the messages `k → i`, `k ≠ j`, reaches
the same values from every initialization after finitely many parallel sweeps.

## Main results

* `SimpleGraph.IsAcyclic.insert_biUnion_branch`: the recursive decomposition of a branch;
* `SimpleGraph.IsTree.sum_card_branch_add_one`, `SimpleGraph.IsTree.card_branch_add_card_branch`:
  the sizes of the branches at a vertex, and on the two sides of an edge;
* `SimpleGraph.IsAcyclic.filter_edgeFinset_insert_biUnion_branch`: the edges inside it;
* `SimpleGraph.IsAcyclic.iterate_messagePassing_eq`: parallel message passing stabilizes;
* `SimpleGraph.IsAcyclic.existsUnique_isFixedPt_messagePassing`: it has one fixed point.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The branch of `G` at `i` seen from `j`: the vertices reachable from `i` once the edge `ij` is
deleted. -/
noncomputable def branch (i j : V) : Finset V :=
  {v | (G.deleteEdges {s(i, j)}).Reachable i v}

variable {G} {i j k l u v : V}

@[simp] theorem mem_branch : v ∈ G.branch i j ↔ (G.deleteEdges {s(i, j)}).Reachable i v := by
  classical simp [branch]

theorem self_mem_branch : i ∈ G.branch i j := mem_branch.2 .rfl

theorem card_branch_pos : 0 < (G.branch i j).card := card_pos.2 ⟨i, self_mem_branch⟩

/-- A walk avoiding `j` shows that its end is in the branch at its start seen from `j`. -/
theorem mem_branch_of_walk (p : G.Walk i v) (hj : j ∉ p.support) : v ∈ G.branch i j :=
  mem_branch.2 ⟨p.toDeleteEdge s(i, j) fun h => hj (p.snd_mem_support_of_mem_edges h)⟩

theorem IsAcyclic.notMem_branch (hG : G.IsAcyclic) (h : G.Adj i j) : j ∉ G.branch i j :=
  fun hj => isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG h) (mem_branch.1 hj)

/-- In a forest the branch at a neighbour `k` of `i`, seen from `i`, consists of the ends of the
walks from `k` which avoid `i`. -/
theorem IsAcyclic.mem_branch_iff (hG : G.IsAcyclic) (h : G.Adj k i) :
    v ∈ G.branch k i ↔ ∃ p : G.Walk k v, i ∉ p.support := by
  classical
  refine ⟨fun hv => ?_, fun ⟨p, hp⟩ => mem_branch_of_walk p hp⟩
  obtain ⟨q⟩ := mem_branch.1 hv
  refine ⟨q.mapLe (deleteEdges_le _), fun hi => hG.notMem_branch h ?_⟩
  rw [Walk.support_mapLe_eq_support] at hi
  exact mem_branch.2 ⟨q.takeUntil i hi⟩

/-- A branch is closed under adjacency, apart from the vertex it is seen from. -/
theorem IsAcyclic.mem_branch_of_adj (hG : G.IsAcyclic) (h : G.Adj k i) (hu : u ∈ G.branch k i)
    (huv : G.Adj u v) (hv : v ≠ i) : v ∈ G.branch k i := by
  obtain ⟨p, hp⟩ := (hG.mem_branch_iff h).1 hu
  refine mem_branch_of_walk (p.concat huv) fun hi => ?_
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hi
  exact hi.elim hp fun h => hv h.symm

/-- The branches at two different neighbours of `i` are disjoint. -/
theorem IsAcyclic.eq_of_mem_branch (hG : G.IsAcyclic) (hk : G.Adj k i) (hl : G.Adj l i)
    (hvk : v ∈ G.branch k i) (hvl : v ∈ G.branch l i) : k = l := by
  by_contra hkl
  obtain ⟨p, hp⟩ := (hG.mem_branch_iff hk).1 hvk
  obtain ⟨q, hq⟩ := (hG.mem_branch_iff hl).1 hvl
  refine hG.notMem_branch hk (mem_branch.2 ?_)
  have h1 : (G.deleteEdges {s(k, i)}).Reachable k v := mem_branch.1 hvk
  have h2 : (G.deleteEdges {s(k, i)}).Reachable l v :=
    ⟨q.toDeleteEdge _ fun h => hq (q.snd_mem_support_of_mem_edges h)⟩
  have h3 : (G.deleteEdges {s(k, i)}).Adj l i := by
    refine deleteEdges_adj.2 ⟨hl, fun h => ?_⟩
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hkl rfl
    · exact hl.ne rfl
  exact (h1.trans h2.symm).trans h3.reachable

theorem IsAcyclic.pairwiseDisjoint_branch (hG : G.IsAcyclic) {T : Finset V}
    (hT : ∀ k ∈ T, G.Adj i k) : (T : Set V).PairwiseDisjoint fun k => G.branch k i :=
  fun _ hk _ hl hkl => Finset.disjoint_left.2 fun _ hvk hvl =>
    hkl (hG.eq_of_mem_branch (hT _ hk).symm (hT _ hl).symm hvk hvl)

/-- A vertex joined to `i` by a path is `i` or lies in the branch at the first step. -/
theorem eq_or_mem_branch_of_reachable {H : SimpleGraph V} (hH : H ≤ G) (h : H.Reachable i v) :
    v = i ∨ ∃ k, H.Adj i k ∧ v ∈ G.branch k i := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  cases p with
  | nil => exact .inl rfl
  | cons hadj q =>
    rw [Walk.cons_isPath_iff] at hp
    refine .inr ⟨_, hadj, mem_branch_of_walk (q.mapLe hH) ?_⟩
    rw [Walk.support_mapLe_eq_support]
    exact hp.2

theorem IsAcyclic.card_branch_lt (hG : G.IsAcyclic) (h : G.Adj i k) (hkj : k ≠ j) :
    (G.branch k i).card < (G.branch i j).card := by
  refine card_lt_card (ssubset_iff_of_subset (fun v hv => ?_) |>.2
    ⟨i, self_mem_branch, hG.notMem_branch h.symm⟩)
  -- `v` is reached from `i` through `k`, without using the edge `ij`
  obtain ⟨p, hp⟩ := (hG.mem_branch_iff h.symm).1 hv
  have h1 : (G.deleteEdges {s(i, j)}).Adj i k := by
    refine deleteEdges_adj.2 ⟨h, fun h' => ?_⟩
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h') with ⟨-, h'⟩ | ⟨rfl, rfl⟩
    · exact hkj h'
    · exact h.ne rfl
  exact mem_branch.2 (h1.reachable.trans
    ⟨p.toDeleteEdge _ fun h' => hp (p.fst_mem_support_of_mem_edges h')⟩)

variable [DecidableEq V] [DecidableRel G.Adj]

/-- **A branch is its root and the branches at the other neighbours.** -/
theorem IsAcyclic.insert_biUnion_branch (hG : G.IsAcyclic) (i j : V) :
    insert i (((G.neighborFinset i).erase j).biUnion fun k => G.branch k i) = G.branch i j := by
  ext v
  simp only [mem_insert, mem_biUnion, mem_erase, mem_neighborFinset]
  constructor
  · rintro (rfl | ⟨k, ⟨hkj, hik⟩, hv⟩)
    · exact self_mem_branch
    obtain ⟨p, hp⟩ := (hG.mem_branch_iff hik.symm).1 hv
    refine mem_branch.2 ?_
    have h1 : (G.deleteEdges {s(i, j)}).Adj i k := by
      refine deleteEdges_adj.2 ⟨hik, fun h => ?_⟩
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨-, h⟩ | ⟨rfl, rfl⟩
      · exact hkj h
      · exact hik.ne rfl
    exact h1.reachable.trans
      ⟨p.toDeleteEdge _ fun h => hp (p.fst_mem_support_of_mem_edges h)⟩
  · intro hv
    refine (eq_or_mem_branch_of_reachable (deleteEdges_le _) (mem_branch.1 hv)).imp id
      fun ⟨k, hk, hvk⟩ => ?_
    rw [deleteEdges_adj] at hk
    exact ⟨k, ⟨fun h => hk.2 (by rw [h]; rfl), hk.1⟩, hvk⟩

/-- In a tree, a vertex and the branches at all its neighbours exhaust the vertices. -/
theorem IsTree.insert_biUnion_branch (hG : G.IsTree) (i : V) :
    insert i ((G.neighborFinset i).biUnion fun k => G.branch k i) = univ := by
  refine eq_univ_of_forall fun v => ?_
  simp only [mem_insert, mem_biUnion, mem_neighborFinset]
  exact eq_or_mem_branch_of_reachable le_rfl (hG.connected.preconnected i v)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The two branches of an edge of a forest are disjoint. -/
theorem IsAcyclic.disjoint_branch (hG : G.IsAcyclic) (h : G.Adj i j) :
    Disjoint (G.branch i j) (G.branch j i) := by
  classical
  rw [← hG.insert_biUnion_branch i j, disjoint_insert_left, disjoint_biUnion_left]
  refine ⟨hG.notMem_branch h.symm, fun k hk => ?_⟩
  have hk' := mem_erase.1 hk
  exact hG.pairwiseDisjoint_branch (i := i) (T := G.neighborFinset i)
    (fun k hk => (mem_neighborFinset ..).1 hk) hk'.2 ((mem_neighborFinset ..).2 h) hk'.1

omit [DecidableRel G.Adj] in
/-- The two branches of an edge of a tree cover the tree. -/
theorem IsTree.branch_union_branch (hG : G.IsTree) (h : G.Adj i j) :
    G.branch i j ∪ G.branch j i = univ := by
  classical
  have hN : (G.neighborFinset i).biUnion (fun k => G.branch k i) = G.branch j i ∪
      ((G.neighborFinset i).erase j).biUnion fun k => G.branch k i := by
    conv_lhs => rw [← insert_erase ((mem_neighborFinset ..).2 h : j ∈ G.neighborFinset i),
      biUnion_insert]
  rw [← hG.isAcyclic.insert_biUnion_branch i j, insert_union, union_comm, ← hN]
  exact hG.insert_biUnion_branch i

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The sizes of the two branches of an edge of a tree add up to the number of vertices. -/
theorem IsTree.card_branch_add_card_branch (hG : G.IsTree) (h : G.Adj i j) :
    (G.branch i j).card + (G.branch j i).card = Fintype.card V := by
  classical
  rw [← card_union_of_disjoint (hG.isAcyclic.disjoint_branch h), hG.branch_union_branch h,
    card_univ]

omit [DecidableEq V] in
/-- The branches at the neighbours of a vertex of a tree contain every other vertex once. -/
theorem IsTree.sum_card_branch_add_one (hG : G.IsTree) (i : V) :
    ∑ k ∈ G.neighborFinset i, (G.branch k i).card + 1 = Fintype.card V := by
  classical
  have hT : ∀ k ∈ G.neighborFinset i, G.Adj i k := fun k hk => (mem_neighborFinset ..).1 hk
  have hi : i ∉ (G.neighborFinset i).biUnion fun k => G.branch k i := by
    rw [mem_biUnion]
    exact fun ⟨k, hk, h⟩ => hG.isAcyclic.notMem_branch (hT k hk).symm h
  rw [← card_biUnion (hG.isAcyclic.pairwiseDisjoint_branch hT), ← card_insert_of_notMem hi,
    hG.insert_biUnion_branch, card_univ]

omit [DecidableEq V] in
/-- The branch at a leaf is the leaf. -/
theorem IsTree.card_branch_of_degree_eq_one (hG : G.IsTree) (h : G.Adj i j)
    (hi : G.degree i = 1) : (G.branch i j).card = 1 := by
  have hN : G.neighborFinset i = {j} := by
    obtain ⟨k, hk⟩ := card_eq_one.1 ((G.card_neighborFinset_eq_degree i).trans hi)
    have : j ∈ G.neighborFinset i := (mem_neighborFinset ..).2 h
    rw [hk, mem_singleton] at this
    rw [hk, this]
  have h1 := hG.sum_card_branch_add_one i
  have h2 := hG.card_branch_add_card_branch h
  rw [hN, sum_singleton] at h1
  omega

/-- **The edges inside a root and some of its branches** are the edges from the root to the chosen
neighbours and the edges inside each branch. -/
theorem IsAcyclic.filter_edgeFinset_insert_biUnion_branch (hG : G.IsAcyclic) {T : Finset V}
    (hT : ∀ k ∈ T, G.Adj i k) :
    {e ∈ G.edgeFinset | e ∈ (insert i (T.biUnion fun k => G.branch k i)).sym2} =
      T.image (fun k => s(i, k)) ∪
        T.biUnion fun k => {e ∈ G.edgeFinset | e ∈ (G.branch k i).sym2} := by
  ext e
  induction e with
  | _ a b =>
    simp only [mem_filter, mem_edgeFinset, mem_edgeSet, mk_mem_sym2_iff, mem_insert,
      mem_biUnion, mem_union, mem_image]
    -- a neighbour of the root inside a chosen branch is the root of that branch
    have key {c k : V} (hk : k ∈ T) (hc : c ∈ G.branch k i) (hic : G.Adj i c) : c = k :=
      hG.eq_of_mem_branch hic.symm (hT k hk).symm self_mem_branch hc
    constructor
    · rintro ⟨hab, ha, hb⟩
      rcases ha with rfl | ⟨k, hk, ha⟩
      · obtain rfl | ⟨l, hl, hb⟩ := hb
        · exact absurd hab (G.irrefl)
        obtain rfl := key hl hb hab
        exact .inl ⟨_, hl, rfl⟩
      · by_cases hbi : b = i
        · obtain rfl := key hk ha (hbi ▸ hab.symm)
          exact .inl ⟨_, hk, by rw [hbi, Sym2.eq_swap]⟩
        exact .inr ⟨k, hk, hab, ha, hG.mem_branch_of_adj (hT k hk).symm ha hab hbi⟩
    · rintro (⟨k, hk, h⟩ | ⟨k, hk, hab, ha, hb⟩)
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hT _ hk, .inl rfl, .inr ⟨_, hk, self_mem_branch⟩⟩
        · exact ⟨(hT _ hk).symm, .inr ⟨_, hk, self_mem_branch⟩, .inl rfl⟩
      · exact ⟨hab, .inr ⟨k, hk, ha⟩, .inr ⟨k, hk, hb⟩⟩

section MessagePassing

variable {M : V → V → Type*} {F : (∀ i j, M i j) → ∀ i j, M i j}

/-- **Message passing on a forest stabilizes.** Suppose the new message `i → j` only uses the old
messages `k → i` with `k` a neighbour of `i` other than `j`. Then after at least as many parallel
sweeps as the branch at `i` seen from `j` has vertices, the message `i → j` no longer depends on
the number of sweeps, nor on the initialization. -/
theorem IsAcyclic.iterate_messagePassing_eq (hG : G.IsAcyclic)
    (hF : ∀ i j m m', (∀ k ∈ (G.neighborFinset i).erase j, m k i = m' k i) → F m i j = F m' i j)
    {n n' : ℕ} (hn : (G.branch i j).card ≤ n) (hn' : (G.branch i j).card ≤ n')
    (m m' : ∀ i j, M i j) : F^[n] m i j = F^[n'] m' i j := by
  induction n generalizing i j n' with
  | zero => exact absurd hn card_branch_pos.not_ge
  | succ n ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (card_branch_pos.trans_le hn').ne'
    rw [iterate_succ_apply', iterate_succ_apply']
    refine hF i j _ _ fun k hk => ?_
    rw [mem_erase, mem_neighborFinset] at hk
    have h := hG.card_branch_lt hk.2 hk.1
    exact ih (by omega) (by omega)

/-- As many sweeps as there are vertices give a fixed point, from any initialization. -/
theorem IsAcyclic.isFixedPt_iterate_messagePassing (hG : G.IsAcyclic)
    (hF : ∀ i j m m', (∀ k ∈ (G.neighborFinset i).erase j, m k i = m' k i) → F m i j = F m' i j)
    (m : ∀ i j, M i j) : IsFixedPt F (F^[Fintype.card V] m) := by
  refine funext fun i => funext fun j => ?_
  rw [← iterate_succ_apply' F]
  exact hG.iterate_messagePassing_eq hF ((card_le_univ _).trans (Nat.le_succ _))
    (card_le_univ _) m m

/-- A fixed point is what any initialization reaches. -/
theorem IsAcyclic.iterate_messagePassing_eq_of_isFixedPt (hG : G.IsAcyclic)
    (hF : ∀ i j m m', (∀ k ∈ (G.neighborFinset i).erase j, m k i = m' k i) → F m i j = F m' i j)
    {m₀ : ∀ i j, M i j} (h₀ : IsFixedPt F m₀) {n : ℕ} (hn : (G.branch i j).card ≤ n)
    (m : ∀ i j, M i j) : F^[n] m i j = m₀ i j := by
  rw [hG.iterate_messagePassing_eq hF hn hn m m₀, (h₀.iterate n).eq]

/-- **Message passing on a forest has exactly one fixed point**, provided there is an
initialization at all. -/
theorem IsAcyclic.existsUnique_isFixedPt_messagePassing (hG : G.IsAcyclic)
    (hF : ∀ i j m m', (∀ k ∈ (G.neighborFinset i).erase j, m k i = m' k i) → F m i j = F m' i j)
    [Nonempty (∀ i j, M i j)] : ∃! m, IsFixedPt F m := by
  obtain ⟨m⟩ := ‹Nonempty (∀ i j, M i j)›
  refine ⟨_, hG.isFixedPt_iterate_messagePassing hF m, fun m' hm' => ?_⟩
  funext i j
  exact (hG.iterate_messagePassing_eq_of_isFixedPt hF hm' (card_le_univ _) m).symm

end MessagePassing

end SimpleGraph
