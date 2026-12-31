/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.OddTreeAmplitude
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ConnectedDegree

/-!
# The amplitude of a tree given by a set of bonds

A set `F` of bonds with two ends, connected and with one vertex more than bonds, is a tree on the
vertices which it touches. When all these vertices have odd degree at most four, its sum over weak
orders at `exp (2 π i / r)` is the tree amplitude, so it is a nonzero real number of sign
`(-1) ^ (r - 1)`.

## Main results

* `Finset.exists_pos_weakOrderSum_boundary_exp`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, equations (A.5) and (A.6).
-/

public section

open Finset SimpleGraph

namespace Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
/-- An unsplittable set of bonds is connected as a graph on the vertices which it touches. -/
private lemma connected_of_bonds [Finite V] (a b : E → V) (F : Finset E)
    (hsplit : ∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W)
    (G : SimpleGraph (F.image a ∪ F.image b : Finset V))
    [Nonempty (F.image a ∪ F.image b : Finset V)]
    (hadj : ∀ e ∈ F, ∃ (ha : a e ∈ F.image a ∪ F.image b) (hb : b e ∈ F.image a ∪ F.image b),
      G.Adj ⟨a e, ha⟩ ⟨b e, hb⟩) : G.Connected := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r⟩ := ‹Nonempty (F.image a ∪ F.image b : Finset V)›
  set R := univ.filter fun v ↦ ∃ h : v ∈ F.image a ∪ F.image b, G.Reachable r ⟨v, h⟩ with hR
  have hab (e : E) (he : e ∈ F) : a e ∈ R ↔ b e ∈ R := by
    obtain ⟨ha, hb, h⟩ := hadj e he
    simp only [hR, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hr⟩ ↦ ⟨hb, hr.trans h.reachable⟩,
      fun ⟨_, hr⟩ ↦ ⟨ha, hr.trans h.symm.reachable⟩⟩
  have hrR : r.val ∈ R := mem_filter.2 ⟨mem_univ _, r.property, .rfl⟩
  have hall : ∀ e ∈ F, a e ∈ R := by
    refine (hsplit R hab).resolve_right fun hnone ↦ ?_
    obtain h | h := mem_union.1 r.property
    all_goals obtain ⟨e, he, h⟩ := mem_image.1 h
    · exact hnone e he (h ▸ hrR)
    · exact hnone e he ((hab e he).2 (h ▸ hrR))
  have hreach (x : (F.image a ∪ F.image b : Finset V)) : G.Reachable r x := by
    have hx : x.val ∈ R := by
      obtain h | h := mem_union.1 x.property
      all_goals obtain ⟨e, he, h⟩ := mem_image.1 h
      exacts [h ▸ hall e he, h ▸ (hab e he).1 (hall e he)]
    exact (mem_filter.1 hx).2.2
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

omit [Fintype V] [DecidableEq E] in
/-- The degree of a vertex of the tree of bonds is the number of bonds at it, and it is odd when
the boundary does not vanish there. -/
private lemma degree_eq_and_odd (a b : E → V) (F : Finset E)
    (G : SimpleGraph (F.image a ∪ F.image b : Finset V)) [DecidableRel G.Adj] (φ : F ≃ G.edgeSet)
    (hmem : ∀ (e : F) (x : (F.image a ∪ F.image b : Finset V)),
      x ∈ (φ e).val ↔ x.val = a e.val ∨ x.val = b e.val)
    (hinj : Set.InjOn (fun B : Finset E ↦ ∑ e ∈ B,
      (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) F.powerset)
    (x : (F.image a ∪ F.image b : Finset V))
    (hx : (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) x.val ≠ 0) :
    G.degree x = #{e ∈ F | a e = x.val ∨ b e = x.val} ∧ Odd (G.degree x) := by
  classical
  have hdeg : G.degree x = #{e ∈ F | a e = x.val ∨ b e = x.val} := by
    rw [← SimpleGraph.IsTree.card_incident, card_filter, card_filter,
      ← φ.sum_comp, ← sum_coe_sort F fun e ↦ if a e = x.val ∨ b e = x.val then 1 else 0]
    exact sum_congr rfl fun e _ ↦ if_congr ((hmem e x).trans (by simp only [eq_comm])) rfl rfl
  refine ⟨hdeg, hdeg ▸ ZMod.natCast_eq_one_iff_odd.1 ?_⟩
  have h : (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) x.val =
      (#{e ∈ F | a e = x.val ∨ b e = x.val} : ZMod 2) := by
    rw [Finset.sum_apply, ← sum_boole]
    refine sum_congr rfl fun e he ↦ ?_
    have hloop := Finsupp.ne_of_injOn_sum_boundary a b hinj he
    simp only [Pi.add_apply, Pi.single_apply, eq_comm (a := x.val)]
    by_cases ha : a e = x.val
    · simp [ha, show b e ≠ x.val from fun hb ↦ hloop (ha.trans hb.symm)]
    · simp [ha]
  rw [← h]
  exact (show ∀ y : ZMod 2, y ≠ 0 → y = 1 by decide) _ hx

omit [DecidableEq E] in
/-- The number of flipped spins of a set of bonds is its number of vertices of odd degree in the
tree of bonds. -/
private lemma hammingNorm_boundary_eq_card_oddVertices (a b : E → V) (F : Finset E)
    (G : SimpleGraph (F.image a ∪ F.image b : Finset V)) (φ : F ≃ G.edgeSet)
    (hmem : ∀ (e : F) (x : (F.image a ∪ F.image b : Finset V)),
      x ∈ (φ e).val ↔ x.val = a e.val ∨ x.val = b e.val)
    (hinj : Set.InjOn (fun B : Finset E ↦ ∑ e ∈ B,
      (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) F.powerset) (D : Finset F) :
    hammingNorm (∑ e ∈ D, (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) =
      #(G.oddVertices (D.map φ.toEmbedding)) := by
  classical
  have hloop (e : F) : a e.val ≠ b e.val := Finsupp.ne_of_injOn_sum_boundary a b hinj e.property
  have hrestrict (x : (F.image a ∪ F.image b : Finset V)) :
      (∑ e ∈ D, (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) x.val =
        (∑ e ∈ D.map φ.toEmbedding, fun y ↦ if y ∈ e.val then (1 : ZMod 2) else 0) x := by
    rw [sum_map, Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [Equiv.toEmbedding_apply, hmem, Pi.add_apply, Pi.single_apply]
    by_cases ha : x.val = a e.val
    · simp [ha, hloop e]
    · simp [ha]
  have hsupp (v : V)
      (hv : (∑ e ∈ D, (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) v ≠ 0) :
      v ∈ F.image a ∪ F.image b := by
    rw [Finset.sum_apply] at hv
    obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero hv
    by_contra hmemv
    rw [mem_union, not_or] at hmemv
    have h1 : v ≠ a e.val := fun h ↦ hmemv.1 (h ▸ mem_image_of_mem a e.property)
    have h2 : v ≠ b e.val := fun h ↦ hmemv.2 (h ▸ mem_image_of_mem b e.property)
    simp [h1, h2] at he
  rw [← SimpleGraph.hammingNorm_sum_incidence, hammingNorm, hammingNorm]
  refine (card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun v hv ↦ ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, hrestrict x ▸ (mem_filter.1 hx).2⟩
  · have hv' := (mem_filter.1 hv).2
    exact ⟨⟨v, hsupp v hv'⟩, mem_filter.2 ⟨mem_univ _, (hrestrict ⟨v, hsupp v hv'⟩) ▸ hv'⟩, rfl⟩

omit [Fintype V] [DecidableEq E] in
/-- A connected set of bonds with distinct boundaries and one vertex more than bonds is the edge set
of a tree on the vertices which it touches. -/
private lemma exists_tree_of_bonds [Finite V] (a b : E → V) (F : Finset E)
    (hsplit : ∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W)
    (hcard : #(F.image a ∪ F.image b) = #F + 1) :
    ∃ (G : SimpleGraph (F.image a ∪ F.image b : Finset V)) (φ : F ≃ G.edgeSet), G.IsTree ∧
      ∀ (e : F) (x : (F.image a ∪ F.image b : Finset V)),
        x ∈ (φ e).val ↔ x.val = a e.val ∨ x.val = b e.val := by
  set T := F.image a ∪ F.image b with hT
  have ha (e : F) : a e.val ∈ T := mem_union_left _ (mem_image_of_mem a e.property)
  have hb (e : F) : b e.val ∈ T := mem_union_right _ (mem_image_of_mem b e.property)
  set edge : F → Sym2 T := fun e ↦ s(⟨a e.val, ha e⟩, ⟨b e.val, hb e⟩) with hedge
  have hinj := Finsupp.injOn_sum_boundary_powerset a b F hsplit hcard
  have hsingle (e : F) : {e.val} ∈ (F.powerset : Set (Finset E)) := by
    simp
  have hloop (e : F) : a e.val ≠ b e.val := Finsupp.ne_of_injOn_sum_boundary a b hinj e.property
  have hedge_inj : Function.Injective edge := fun e e' h ↦ by
    refine Subtype.ext (singleton_injective (hinj (hsingle e) (hsingle e') ?_))
    simp only [sum_singleton]
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 h
    all_goals rw [Subtype.mk.injEq] at h1 h2
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  set G : SimpleGraph T := SimpleGraph.fromEdgeSet (Set.range edge) with hG
  have hGedge : G.edgeSet = Set.range edge := by
    rw [hG, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨e, rfl⟩ h
    exact hloop e (Subtype.ext_iff.1 (Sym2.mk_isDiag_iff.1 h))
  set φ : F ≃ G.edgeSet := (Equiv.ofInjective edge hedge_inj).trans
    (Equiv.subtypeEquivRight fun x ↦ by rw [hGedge]) with hφ
  have hmem (e : F) (x : T) : x ∈ (φ e).val ↔ x.val = a e.val ∨ x.val = b e.val := by
    change x ∈ edge e ↔ _
    simp only [hedge, Sym2.mem_iff, Subtype.ext_iff]
  have hcardE : Nat.card G.edgeSet + 1 = Nat.card T := by
    rw [← Nat.card_congr φ, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, hcard]
  have hadj (e : F) : G.Adj ⟨a e.val, ha e⟩ ⟨b e.val, hb e⟩ := by
    rw [← mem_edgeSet, hGedge]
    exact ⟨e, rfl⟩
  have hne : Nonempty T := (card_pos.1 (by omega : 0 < #T)).to_subtype
  refine ⟨G, φ, isTree_iff_connected_and_card.2 ⟨?_, hcardE⟩, hmem⟩
  exact connected_of_bonds a b F hsplit G fun e he ↦ ⟨ha ⟨e, he⟩, hb ⟨e, he⟩, hadj ⟨e, he⟩⟩

/-- **The sign of the amplitude of a tree of bonds** (Li, Li, Qi and Sun, equation (A.6)): let `F`
be a connected set of bonds with one vertex more than bonds, whose `2 r` vertices all have odd
degree at most four. At `ζ = exp (π i / r)` the sum of `F` over weak orders, with weights
`ζ ^ |∂D| / (1 - ζ ^ |∂D|)`, is a nonzero real number of sign `(-1) ^ (r - 1)`. -/
theorem exists_pos_weakOrderSum_boundary_exp (a b : E → V) (F : Finset E)
    (hsplit : ∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W)
    (hcard : #(F.image a ∪ F.image b) = #F + 1) {r : ℕ} (hr : 2 ≤ r)
    (hsize : #(F.image a ∪ F.image b) = 2 * r)
    (hodd : ∀ v ∈ F.image a ∪ F.image b,
      (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) v ≠ 0)
    (hdeg : ∀ v, #{e ∈ F | a e = v ∨ b e = v} ≤ 4) :
    ∃ c : ℝ, 0 < c ∧ weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
      (fun D : Finset F ↦ Complex.exp (Real.pi * Complex.I / r) ^ hammingNorm (∑ e ∈ D,
          (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) *
        Ring.inverse (1 - Complex.exp (Real.pi * Complex.I / r) ^ hammingNorm (∑ e ∈ D,
          (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)))) univ =
      (-1) ^ (r - 1) * (c : ℂ) := by
  classical
  obtain ⟨G, φ, hG, hmem⟩ := exists_tree_of_bonds a b F hsplit hcard
  have hboundary (D : Finset F) :
      hammingNorm (∑ e ∈ D, (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) =
        #(G.oddVertices (D.map φ.toEmbedding)) :=
    hammingNorm_boundary_eq_card_oddVertices a b F G φ hmem
      (Finsupp.injOn_sum_boundary_powerset a b F hsplit hcard) D
  have hdegree (x : (F.image a ∪ F.image b : Finset V)) : G.degree x = 1 ∨ G.degree x = 3 := by
    have h := degree_eq_and_odd a b F G φ hmem
      (Finsupp.injOn_sum_boundary_powerset a b F hsplit hcard) x (hodd _ x.property)
    have := hdeg x.val
    obtain ⟨⟨k, hk⟩, h'⟩ := And.symm h
    omega
  obtain ⟨c, hc, h⟩ := hG.exists_pos_treeAmplitude_exp hdegree hr (by rw [Fintype.card_coe, hsize])
  refine ⟨c, hc, h ▸ ?_⟩
  rw [treeAmplitude_eq_weakOrderSum, ← univ_map_equiv_to_embedding φ, weakOrderSum_map_of_isEmpty]
  refine weakOrderSum_congr _ _ _ _ fun D _ _ _ ↦ ?_
  have hq : Complex.exp (2 * Real.pi * Complex.I / r) =
      Complex.exp (Real.pi * Complex.I / r) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have heven : 2 * (#(G.oddVertices (D.map φ.toEmbedding)) / 2) =
      #(G.oddVertices (D.map φ.toEmbedding)) :=
    Nat.two_mul_div_two_of_even (SimpleGraph.IsTree.even_card_oddVertices (G := G) _)
  rw [Function.comp_apply, hboundary, hq, ← pow_mul, heven, Ring.inverse_eq_inv']

omit [Fintype V] in
/-- The vertices touched by the bonds of a caterpillar. -/
private lemma image_union_image_caterpillar (a b : E → V) {n : ℕ} (s : Fin (n + 2) → V)
    (t : Fin n → V) (g : Fin (n + 1) ⊕ Fin n → E) (hends : ∀ x, s(a (g x), b (g x)) =
      Sum.elim (fun i ↦ s(s i.castSucc, s i.succ)) (fun i ↦ s(s i.castSucc.succ, t i)) x) :
    (univ.image g).image a ∪ (univ.image g).image b = univ.image (Sum.elim s t) := by
  have hmem (v : V) : v ∈ (univ.image g).image a ∪ (univ.image g).image b ↔
      ∃ x, v ∈ s(a (g x), b (g x)) := by
    simp [image_image, Sym2.mem_iff, exists_or, eq_comm]
  ext v
  simp only [hmem, hends, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i | i, hv⟩ <;> rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [⟨.inl _, rfl⟩, ⟨.inl _, rfl⟩, ⟨.inl _, rfl⟩, ⟨.inr _, rfl⟩]
  · rintro ⟨j | i, rfl⟩
    · induction j using Fin.lastCases with
      | last => exact ⟨.inl (Fin.last n), Sym2.mem_iff.2 (Or.inr rfl)⟩
      | cast j => exact ⟨.inl j, Sym2.mem_mk_left _ _⟩
    · exact ⟨.inr i, Sym2.mem_mk_right _ _⟩

omit [Fintype V] [DecidableEq V] in
/-- A caterpillar is connected. -/
private lemma connected_caterpillar (a b : E → V) {n : ℕ} (s : Fin (n + 2) → V)
    (t : Fin n → V) (g : Fin (n + 1) ⊕ Fin n → E) (hends : ∀ x, s(a (g x), b (g x)) =
      Sum.elim (fun i ↦ s(s i.castSucc, s i.succ)) (fun i ↦ s(s i.castSucc.succ, t i)) x)
    (W : Finset V) (hW : ∀ x, a (g x) ∈ W ↔ b (g x) ∈ W) :
    (∀ e ∈ univ.image g, a e ∈ W) ∨ ∀ e ∈ univ.image g, a e ∉ W := by
  have key (x) (u v : V) (h : s(a (g x), b (g x)) = s(u, v)) :
      (u ∈ W ↔ v ∈ W) ∧ (a (g x) ∈ W ↔ u ∈ W) := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
    exacts [⟨hW x, Iff.rfl⟩, ⟨(hW x).symm, hW x⟩]
  have hs (j : Fin (n + 2)) : s j ∈ W ↔ s 0 ∈ W := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (key (.inl j) _ _ (hends _)).1.symm.trans ih
  have ha (x) : a (g x) ∈ W ↔ s 0 ∈ W := by
    rcases x with i | i
    exacts [(key _ _ _ (hends (.inl i))).2.trans (hs _),
      (key _ _ _ (hends (.inr i))).2.trans (hs _)]
  by_cases h0 : s 0 ∈ W
  · exact Or.inl (forall_mem_image.2 fun x _ ↦ (ha x).2 h0)
  · exact Or.inr (forall_mem_image.2 fun x _ ↦ mt (ha x).1 h0)

omit [Fintype V] [DecidableEq E] in
/-- The boundary of a caterpillar modulo two is the indicator of all its vertices. -/
private lemma sum_boundary_caterpillar (a b : E → V) {n : ℕ} (s : Fin (n + 2) → V)
    (t : Fin n → V) (g : Fin (n + 1) ⊕ Fin n → E) (hends : ∀ x, s(a (g x), b (g x)) =
      Sum.elim (fun i ↦ s(s i.castSucc, s i.succ)) (fun i ↦ s(s i.castSucc.succ, t i)) x) :
    ∑ x, (Pi.single (a (g x)) 1 + Pi.single (b (g x)) 1 : V → ZMod 2) =
      ∑ x, Pi.single (Sum.elim s t x) 1 := by
  set δ : V → V → ZMod 2 := fun v ↦ Pi.single v 1 with hδ
  have key (x) (u v : V) (h : s(a (g x), b (g x)) = s(u, v)) :
      δ (a (g x)) + δ (b (g x)) = δ u + δ v := by
    obtain ⟨rfl, rfl⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 h
    exacts [rfl, by rw [h1, h2, add_comm]]
  have h2 (f : V → ZMod 2) : f + f = 0 := funext fun v ↦ CharTwo.add_self_eq_zero _
  change ∑ x, (δ (a (g x)) + δ (b (g x))) = ∑ x, δ (Sum.elim s t x)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    sum_congr rfl fun i _ ↦ key (.inl i) _ _ (hends _),
    sum_congr rfl fun i _ ↦ key (.inr i) _ _ (hends _)]
  simp only [sum_add_distrib, Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦ δ (s i.succ)),
    Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) ↦ δ (s i)), Fin.succ_last]
  set P := ∑ i : Fin n, δ (s i.castSucc.succ)
  set Q := ∑ i : Fin (n + 1), δ (s i.castSucc)
  set R := ∑ i : Fin n, δ (t i)
  set L := δ (s (Fin.last (n + 1)))
  rw [show Q + (P + L) + (P + R) = Q + L + R + (P + P) by abel, h2, add_zero]

omit [Fintype V] [DecidableEq E] in
/-- **Caterpillars are all odd trees** (the zigzag trees of Li, Li, Qi and Sun, proof of
Proposition A.1): take a path `s 0, …, s (n + 1)`, a pendant vertex `t i` at each inner vertex
`s (i + 1)`, all vertices different, and bonds `h`, `w` joining them in either direction. These
bonds form a connected set with `2 n + 2` vertices, one more than bonds, and every vertex has odd
degree. -/
theorem exists_allOdd_tree_of_caterpillar (a b : E → V) {n : ℕ} (s : Fin (n + 2) → V)
    (t : Fin n → V) (hinj : Function.Injective (Sum.elim s t)) (h : Fin (n + 1) → E)
    (w : Fin n → E) (hh : ∀ i, s(a (h i), b (h i)) = s(s i.castSucc, s i.succ))
    (hw : ∀ i, s(a (w i), b (w i)) = s(s i.castSucc.succ, t i)) :
    ∃ F : Finset E, (∃ hg : Function.Injective (Sum.elim h w), F = univ.map ⟨_, hg⟩) ∧
      (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
        (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) ∧
      #(F.image a ∪ F.image b) = #F + 1 ∧ #(F.image a ∪ F.image b) = 2 * (n + 1) ∧
      F.image a ∪ F.image b = univ.image (Sum.elim s t) ∧
      (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) =
        ∑ x, Pi.single (Sum.elim s t x) 1 := by
  classical
  set g : Fin (n + 1) ⊕ Fin n → E := Sum.elim h w with hg
  have hs : Function.Injective s := hinj.comp Sum.inl_injective
  have hst (j : Fin (n + 2)) (i : Fin n) : s j ≠ t i := fun hji ↦
    Sum.inl_ne_inr (hinj (show Sum.elim s t (.inl j) = Sum.elim s t (.inr i) from hji))
  have hends (x : Fin (n + 1) ⊕ Fin n) : s(a (g x), b (g x)) =
      Sum.elim (fun i ↦ s(s i.castSucc, s i.succ)) (fun i ↦ s(s i.castSucc.succ, t i)) x := by
    cases x
    exacts [hh _, hw _]
  have hginj : Function.Injective g := fun x y hxy ↦ by
    have h' := (hends x).symm.trans (hxy ▸ hends y)
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff, hs.eq_iff, hst, (hst _ _).symm,
        and_false, false_and, or_false] at h'
    · obtain ⟨h1, -⟩ | ⟨h1, h2⟩ := h'
      · rw [Fin.castSucc_injective _ h1]
      · have h3 := congrArg Fin.val h1
        have h4 := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h3 h4
        omega
    · exact congrArg _ (hinj.comp Sum.inr_injective h'.2)
  have himage : (univ.image g).image a ∪ (univ.image g).image b = univ.image (Sum.elim s t) :=
    image_union_image_caterpillar a b s t g hends
  have hcard : #(univ.image (Sum.elim s t)) = 2 * (n + 1) := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have hF : #(univ.image g) = 2 * n + 1 := by
    rw [card_image_of_injective _ hginj, card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    ring
  refine ⟨univ.image g, ⟨hginj, (map_eq_image ⟨g, hginj⟩ univ).symm⟩, fun W hW ↦ ?_,
    by rw [himage, hcard, hF]; ring, himage ▸ hcard, himage, ?_⟩
  · exact connected_caterpillar a b s t g hends W fun x ↦ hW _ (mem_image_of_mem g (mem_univ x))
  rw [sum_image hginj.injOn]
  exact sum_boundary_caterpillar a b s t g hends

end Finset
