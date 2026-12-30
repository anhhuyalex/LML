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
    have hloop : a e ≠ b e := fun h ↦ by
      refine (singleton_nonempty e).ne_empty
        (hinj (by simpa using he) (by simp : (∅ : Finset E) ∈ _) ?_)
      simp only [sum_singleton, sum_empty, h]
      exact funext fun v ↦ CharTwo.add_self_eq_zero _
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
  have hloop (e : F) : a e.val ≠ b e.val := fun h ↦ by
    refine (singleton_nonempty e.val).ne_empty
      (hinj (by simp) (by simp : (∅ : Finset E) ∈ _) ?_)
    simp only [sum_singleton, sum_empty, h]
    exact funext fun v ↦ CharTwo.add_self_eq_zero _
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
  have hloop (e : F) : a e.val ≠ b e.val := fun h ↦ by
    refine (singleton_nonempty e.val).ne_empty (hinj (hsingle e) (by simp) ?_)
    simp only [sum_singleton, sum_empty, h]
    exact funext fun v ↦ CharTwo.add_self_eq_zero _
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

end Finset
