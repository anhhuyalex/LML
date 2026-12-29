/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BlockMultiplicative
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Tactic.Group

/-!
# Cluster sums on a Cayley graph

Let `f` be a weight of pairs of elements of a group `Γ`, invariant under left translation and
nonzero for finitely many partners of each element. The *cluster sum* of a connected finite graph
`G` adds, over all placements `x` of its vertices in `Γ` with one vertex at `1`, the product of
`f` over the edges of `G`. It does not depend on the chosen vertex and it is multiplicative over
one-point joins, so the Husimi-Mayer relation holds for these sums. This covers the lattice gases
on `ℤ ^ d`, on discrete tori and on regular trees.

## Main definitions

* `SimpleGraph.clusterWeight`: the cluster sum of a graph, `0` if the graph is not connected.

## Main results

* `SimpleGraph.clusterWeight_eq`: the sum does not depend on the vertex placed at `1`.
* `SimpleGraph.isBlockMultiplicative_clusterWeight`: cluster sums are multiplicative over
  one-point joins.

## References

* J. E. Mayer, M. G. Mayer, *Statistical Mechanics*, Wiley, 1940, Chapter 13.
-/

public section

open Finset Set
open scoped Pointwise

namespace SimpleGraph

variable {Γ R : Type*} [Group Γ] [CommSemiring R]

open scoped Classical in
/-- The sum over the placements of the vertices of a connected graph in `Γ`, with one vertex at
`1`, of the product of `f` over the edges; `0` for a graph that is not connected. The unused
argument `[Finite V]` gives it the type of a weight in `IsBlockMultiplicative`. -/
@[nolint unusedArguments]
noncomputable def clusterWeight (f : Sym2 Γ → R) (V : Type) [Finite V] (G : SimpleGraph V) : R :=
  if h : G.Connected then
    ∑ᶠ x ∈ {x : V → Γ | x h.nonempty.some = 1}, ∏ᶠ e ∈ G.edgeSet, f (e.map x)
  else 0

variable {f : Sym2 Γ → R} {V : Type} [Finite V] {G : SimpleGraph V}

theorem clusterWeight_of_not_connected (hG : ¬G.Connected) : clusterWeight f V G = 0 :=
  dite_eq_right hG

/-- **A connected cluster has finite support.** For a left-invariant weight of pairs with finite
support at `1`, only finitely many placements of a connected graph with a given vertex at `1` have a
nonzero weight. For the Mayer weight of `ℤ^d` or of a regular tree this is the finite support of the
rooted block sums in Theorem 6.6 of Li, Li, Qi and Sun. -/
theorem finite_inter_support_finprod_edgeSet (hinv : ∀ (g : Γ) e, f (e.map (g * ·)) = f e)
    (hfin : {h : Γ | f s(1, h) ≠ 0}.Finite) (hG : G.Connected) (r : V) :
    ({x : V → Γ | x r = 1} ∩ Function.support fun x ↦ ∏ᶠ e ∈ G.edgeSet, f (e.map x)).Finite := by
  classical
  have := Fintype.ofFinite V
  set N : Set Γ := insert 1 {h : Γ | f s(1, h) ≠ 0} with hN
  have hpow (n : ℕ) : (N ^ n).Finite := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ih.mul (hfin.insert 1)
  refine (Set.Finite.pi fun _ : V ↦ hpow (Fintype.card V)).subset fun x ⟨hxr, hx⟩ v _ ↦ ?_
  have hedge {a b : V} (hab : G.Adj a b) : (x a)⁻¹ * x b ∈ N := by
    refine .inr fun h0 ↦ hx ?_
    have h1 : f (s(a, b).map x) = 0 := by
      rw [← hinv (x a)⁻¹, ← h0]
      simp
    change ∏ᶠ e ∈ G.edgeSet, f (e.map x) = 0
    rw [finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite]
    exact prod_eq_zero (i := s(a, b)) ((Set.Finite.mem_toFinset _).2 hab) h1
  have hwalk {a b : V} (p : G.Walk a b) : (x a)⁻¹ * x b ∈ N ^ p.length := by
    induction p with
    | nil => simp
    | @cons a c b h p ih =>
      rw [Walk.length_cons, pow_succ']
      exact ⟨_, hedge h, _, ih, by group⟩
  obtain ⟨p, hp⟩ := (hG.preconnected r v).exists_isPath
  have h := hwalk p
  rw [show x r = 1 from hxr, inv_one, one_mul] at h
  exact Set.pow_subset_pow_right (Set.mem_insert _ _) hp.length_lt.le h

/-- The cluster sum does not depend on the vertex that is placed at `1`. -/
theorem clusterWeight_eq (hinv : ∀ (g : Γ) e, f (e.map (g * ·)) = f e) (hG : G.Connected)
    (r : V) : clusterWeight f V G =
      ∑ᶠ x ∈ {x : V → Γ | x r = 1}, ∏ᶠ e ∈ G.edgeSet, f (e.map x) := by
  rw [clusterWeight, dite_eq_left hG]
  set s := hG.nonempty.some with hs
  have hshift (x : V → Γ) (g : Γ) :
      ∏ᶠ e ∈ G.edgeSet, f (e.map fun v ↦ g * x v) = ∏ᶠ e ∈ G.edgeSet, f (e.map x) :=
    finprod_mem_congr rfl fun e _ ↦ by rw [← hinv g (e.map x), Sym2.map_map]; rfl
  refine finsum_mem_eq_of_bijOn (fun x v ↦ (x r)⁻¹ * x v) ⟨fun x _ ↦ by simp, ?_, ?_⟩
    fun x _ ↦ (hshift x _).symm
  · intro x hx y hy h
    have h' (x : V → Γ) (hx : x s = 1) : (fun v ↦ ((x r)⁻¹ * x s)⁻¹ * ((x r)⁻¹ * x v)) = x := by
      funext v
      rw [hx]
      group
    rw [← h' x hx, ← h' y hy]
    exact congrArg (fun z : V → Γ ↦ fun v ↦ (z s)⁻¹ * z v) h
  · intro y hy
    refine ⟨fun v ↦ (y s)⁻¹ * y v, by simp, ?_⟩
    funext v
    change ((y s)⁻¹ * y r)⁻¹ * ((y s)⁻¹ * y v) = y v
    rw [show y r = 1 from hy]
    group

/-- The product of two sums over sets, each with finitely many nonzero terms. -/
private lemma finsum_mem_prod_mul {α β : Type*} {s : Set α} {t : Set β} {F : α → R} {H : β → R}
    (hF : (s ∩ F.support).Finite) (hH : (t ∩ H.support).Finite) :
    ∑ᶠ p ∈ s ×ˢ t, F p.1 * H p.2 = (∑ᶠ a ∈ s, F a) * ∑ᶠ b ∈ t, H b := by
  classical
  rw [finsum_mem_eq_sum F hF, finsum_mem_eq_sum H hH, sum_mul_sum, ← sum_product']
  refine finsum_mem_eq_sum_of_subset _ (fun p ⟨⟨h1, h2⟩, h⟩ ↦ ?_) fun p hp ↦ ?_
  · rw [coe_product]
    exact ⟨hF.mem_toFinset.2 ⟨h1, left_ne_zero_of_mul h⟩,
      hH.mem_toFinset.2 ⟨h2, right_ne_zero_of_mul h⟩⟩
  · rw [coe_product] at hp
    exact ⟨(hF.mem_toFinset.1 hp.1).1, (hH.mem_toFinset.1 hp.2).1⟩

private lemma clusterWeight_iso (hinv : ∀ (g : Γ) e, f (e.map (g * ·)) = f e) {W : Type}
    [Finite W] {H : SimpleGraph W} (φ : G ≃g H) : clusterWeight f V G = clusterWeight f W H := by
  by_cases hG : G.Connected
  swap
  · rw [clusterWeight_of_not_connected hG,
      clusterWeight_of_not_connected (mt φ.connected_iff.2 hG)]
  obtain ⟨r⟩ := hG.nonempty
  rw [clusterWeight_eq hinv hG r, clusterWeight_eq hinv (φ.connected_iff.1 hG) (φ r)]
  refine finsum_mem_eq_of_bijOn (fun x w ↦ x (φ.symm w))
    ⟨fun x hx ↦ by simpa using hx, fun x _ y _ h ↦ ?_, fun y hy ↦ ?_⟩ fun x _ ↦ ?_
  · funext v
    simpa using congrFun h (φ v)
  · exact ⟨fun v ↦ y (φ v), hy, by simp⟩
  · refine finprod_mem_eq_of_bijOn (Sym2.map φ) ⟨fun e he ↦ ?_, ?_, fun e he ↦ ?_⟩ fun e _ ↦ ?_
    · exact (φ.map_mem_edgeSet_iff).2 he
    · exact (Sym2.map.injective φ.injective).injOn
    · refine ⟨e.map φ.symm, φ.symm.map_mem_edgeSet_iff.2 he, ?_⟩
      simp [Sym2.map_map]
    · simp [Sym2.map_map]

private lemma clusterWeight_of_unique (hinv : ∀ (g : Γ) e, f (e.map (g * ·)) = f e) [Unique V] :
    clusterWeight f V G = 1 := by
  have hG : G.Connected := ⟨.of_subsingleton⟩
  have h1 : {x : V → Γ | x default = 1} = {1} := by
    ext x
    exact ⟨fun h ↦ funext fun v ↦ by rw [Unique.eq_default v]; exact h, fun h ↦ h ▸ rfl⟩
  have h2 : G.edgeSet = ∅ := by
    rw [edgeSet_eq_empty]
    exact Subsingleton.elim _ _
  rw [clusterWeight_eq hinv hG default, h1, finsum_mem_singleton, h2, finprod_mem_empty]

/-- Cluster sums commute with ring homomorphisms. -/
theorem clusterWeight_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (hinv : ∀ (g : Γ) e, f (e.map (g * ·)) = f e) (hfin : {h : Γ | f s(1, h) ≠ 0}.Finite) :
    clusterWeight (φ ∘ f) V G = φ (clusterWeight f V G) := by
  by_cases hG : G.Connected
  swap
  · rw [clusterWeight_of_not_connected hG, clusterWeight_of_not_connected hG, map_zero]
  obtain ⟨r⟩ := hG.nonempty
  have hinv' (g : Γ) (e) : (φ ∘ f) (e.map (g * ·)) = (φ ∘ f) e := congrArg φ (hinv g e)
  rw [clusterWeight_eq hinv' hG r, clusterWeight_eq hinv hG r]
  have h := φ.toAddMonoidHom.map_finsum_mem' (finite_inter_support_finprod_edgeSet hinv hfin hG r)
  refine (finsum_mem_congr rfl fun x _ ↦ ?_).trans h.symm
  rw [finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite,
    finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite]
  exact (map_prod φ _ _).symm

/-- A walk inside a one-point join that ends at the join point stays on its side. -/
private lemma reachable_induce_of_join {α : Type*} {H : SimpleGraph α} {A B : Set α} {v : α}
    (hadj : ∀ a ∈ A, ∀ b ∈ B, a ≠ v → b ≠ v → ¬H.Adj a b) (hv : v ∈ A)
    {a b : ↥(A ∪ B : Set α)} (p : (H.induce (A ∪ B)).Walk a b) (hb : b.val = v) (ha : a.val ∈ A) :
    (H.induce A).Reachable ⟨a.val, ha⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact (show (⟨_, ha⟩ : A) = ⟨v, hv⟩ from Subtype.ext hb) ▸ .refl _
  | @cons a c b h p ih =>
    by_cases hav : a.val = v
    · exact (show (⟨_, ha⟩ : A) = ⟨v, hv⟩ from Subtype.ext hav) ▸ .refl _
    have hc : c.val ∈ A := by
      by_cases hcv : c.val = v
      · exact hcv ▸ hv
      exact c.property.resolve_right fun hcB ↦ hadj _ ha _ hcB hav hcv h
    exact (show (H.induce A).Adj ⟨a.val, ha⟩ ⟨c.val, hc⟩ from h).reachable.trans (ih hb hc)

section Join

variable {H : SimpleGraph V} {A B : Set V} {v : V}

omit [Finite V] in
private lemma connected_induce_union_iff (hAB : A ∩ B = {v})
    (hadj : ∀ a ∈ A, ∀ b ∈ B, a ≠ v → b ≠ v → ¬H.Adj a b) :
    (H.induce (A ∪ B)).Connected ↔ (H.induce A).Connected ∧ (H.induce B).Connected := by
  have hv : v ∈ A ∩ B := hAB ▸ rfl
  refine ⟨fun h ↦ ⟨?_, ?_⟩,
    fun h ↦ induce_union_connected h.1.preconnected h.2.preconnected ⟨v, hv⟩⟩
  · have : Nonempty A := ⟨⟨v, hv.1⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have key (a : A) : (H.induce A).Reachable a ⟨v, hv.1⟩ := by
      obtain ⟨p⟩ := h.preconnected ⟨a.val, .inl a.property⟩ ⟨v, .inl hv.1⟩
      exact reachable_induce_of_join hadj hv.1 p rfl a.property
    exact (key a).trans (key b).symm
  · have : Nonempty B := ⟨⟨v, hv.2⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have key (b : B) : (H.induce B).Reachable b ⟨v, hv.2⟩ := by
      obtain ⟨p⟩ := h.preconnected ⟨b.val, .inr b.property⟩ ⟨v, .inr hv.2⟩
      exact reachable_induce_of_join (fun a ha c hc hav hcv h ↦ hadj c hc a ha hcv hav h.symm)
        hv.2 (p.map (H.induceHomOfLE (union_comm A B).le).toHom) rfl b.property
    exact (key a).trans (key b).symm

omit [Group Γ] in
/-- The edges of a one-point join are the edges of its two sides. -/
private lemma finprod_edgeSet_induce_union (hAB : A ∩ B = {v})
    (hadj : ∀ a ∈ A, ∀ b ∈ B, a ≠ v → b ≠ v → ¬H.Adj a b) (x : ↥(A ∪ B) → Γ) :
    ∏ᶠ e ∈ (H.induce (A ∪ B)).edgeSet, f (e.map x) =
      (∏ᶠ e ∈ (H.induce A).edgeSet, f (e.map fun a ↦ x (Set.inclusion subset_union_left a))) *
        ∏ᶠ e ∈ (H.induce B).edgeSet,
          f (e.map fun b ↦ x (Set.inclusion subset_union_right b)) := by
  have hv : v ∈ A ∩ B := hAB ▸ rfl
  set iA : A → ↥(A ∪ B) := Set.inclusion subset_union_left with hiA
  set iB : B → ↥(A ∪ B) := Set.inclusion subset_union_right with hiB
  have hA : Function.Injective (Sym2.map iA) := Sym2.map.injective (Set.inclusion_injective _)
  have hB : Function.Injective (Sym2.map iB) := Sym2.map.injective (Set.inclusion_injective _)
  have hsplit : (H.induce (A ∪ B)).edgeSet =
      Sym2.map iA '' (H.induce A).edgeSet ∪ Sym2.map iB '' (H.induce B).edgeSet := by
    refine Set.Subset.antisymm (fun e ↦ ?_) (union_subset ?_ ?_)
    · induction e with
      | mk a b =>
        intro (h : H.Adj a.val b.val)
        by_cases hab : a.val ∈ A ∧ b.val ∈ A
        · exact .inl ⟨s(⟨_, hab.1⟩, ⟨_, hab.2⟩), h, rfl⟩
        by_cases hab' : a.val ∈ B ∧ b.val ∈ B
        · exact .inr ⟨s(⟨_, hab'.1⟩, ⟨_, hab'.2⟩), h, rfl⟩
        have hne {c : V} (hc : c ∉ A ∨ c ∉ B) : c ≠ v := by
          rintro rfl
          exact hc.elim (· hv.1) (· hv.2)
        rcases a.property with ha | ha <;> rcases b.property with hb | hb
        · exact (hab ⟨ha, hb⟩).elim
        · exact (hadj _ ha _ hb (hne (.inr fun h' ↦ hab' ⟨h', hb⟩))
            (hne (.inl fun h' ↦ hab ⟨ha, h'⟩)) h).elim
        · exact (hadj _ hb _ ha (hne (.inr fun h' ↦ hab' ⟨ha, h'⟩))
            (hne (.inl fun h' ↦ hab ⟨h', hb⟩)) h.symm).elim
        · exact (hab' ⟨ha, hb⟩).elim
    all_goals
      rintro _ ⟨e, he, rfl⟩
      induction e with
      | mk a b => exact he
  have hdisj : Disjoint (Sym2.map iA '' (H.induce A).edgeSet)
      (Sym2.map iB '' (H.induce B).edgeSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ ⟨e', -, h⟩
    induction e with
    | mk a b =>
      have key (c : A) (hc : iA c ∈ e'.map iB) : c.val = v := by
        obtain ⟨d, -, hd⟩ := Sym2.mem_map.1 hc
        have hcB : c.val ∈ B := (show d.val = c.val from congrArg Subtype.val hd) ▸ d.property
        exact (hAB ▸ ⟨c.property, hcB⟩ : c.val ∈ ({v} : Set V))
      have ha := key a (h ▸ Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left _ _, rfl⟩)
      have hb := key b (h ▸ Sym2.mem_map.2 ⟨b, Sym2.mem_mk_right _ _, rfl⟩)
      exact (show H.Adj a.val b.val from he).ne (ha.trans hb.symm)
  rw [hsplit, finprod_mem_union hdisj (Set.toFinite _) (Set.toFinite _),
    finprod_mem_image hA.injOn, finprod_mem_image hB.injOn]
  simp only [Sym2.map_map, Function.comp_def]

private lemma clusterWeight_join (hinv : ∀ (g : Γ) e, f (e.map (g * ·)) = f e)
    (hfin : {h : Γ | f s(1, h) ≠ 0}.Finite) (hAB : A ∩ B = {v})
    (hadj : ∀ a ∈ A, ∀ b ∈ B, a ≠ v → b ≠ v → ¬H.Adj a b) :
    clusterWeight f ↥(A ∪ B : Set V) (H.induce (A ∪ B)) =
      clusterWeight f A (H.induce A) * clusterWeight f B (H.induce B) := by
  have hv : v ∈ A ∩ B := hAB ▸ rfl
  have hcon := connected_induce_union_iff hAB hadj
  by_cases h : (H.induce (A ∪ B)).Connected
  swap
  · rw [clusterWeight_of_not_connected h]
    rcases not_and_or.1 (mt hcon.2 h) with h' | h' <;>
      simp [clusterWeight_of_not_connected h']
  obtain ⟨hA, hB⟩ := hcon.1 h
  rw [clusterWeight_eq hinv h ⟨v, .inl hv.1⟩, clusterWeight_eq hinv hA ⟨v, hv.1⟩,
    clusterWeight_eq hinv hB ⟨v, hv.2⟩,
    ← finsum_mem_prod_mul (finite_inter_support_finprod_edgeSet hinv hfin hA _)
      (finite_inter_support_finprod_edgeSet hinv hfin hB _)]
  refine finsum_mem_eq_of_bijOn
    (fun x ↦ (fun a ↦ x (Set.inclusion subset_union_left a),
      fun b ↦ x (Set.inclusion subset_union_right b)))
    ⟨fun x hx ↦ ⟨hx, hx⟩, fun x _ y _ hxy ↦ ?_, fun p hp ↦ ?_⟩
    fun x _ ↦ finprod_edgeSet_induce_union hAB hadj x
  · funext u
    rcases u.property with hu | hu
    · exact congrFun (congrArg Prod.fst hxy) ⟨u.val, hu⟩
    · exact congrFun (congrArg Prod.snd hxy) ⟨u.val, hu⟩
  · classical
    have hB' (u : ↥(A ∪ B : Set V)) (hu : u.val ∉ A) : u.val ∈ B := u.property.resolve_left hu
    set x : ↥(A ∪ B : Set V) → Γ := fun u ↦
      if hu : u.val ∈ A then p.1 ⟨u.val, hu⟩ else p.2 ⟨u.val, hB' u hu⟩ with hx
    have h1 (a : A) : x (Set.inclusion subset_union_left a) = p.1 a := dite_eq_left a.property
    have h2 (b : B) : x (Set.inclusion subset_union_right b) = p.2 b := by
      by_cases hb : b.val ∈ A
      · have hbv : b.val = v := (hAB ▸ ⟨hb, b.property⟩ : b.val ∈ ({v} : Set V))
        rw [show b = ⟨v, hv.2⟩ from Subtype.ext hbv, show p.2 ⟨v, hv.2⟩ = 1 from hp.2]
        exact (dite_eq_left hv.1).trans hp.1
      · exact dite_eq_right hb
    exact ⟨x, (h1 ⟨v, hv.1⟩).trans hp.1, Prod.ext (funext h1) (funext h2)⟩

end Join

/-- **Cluster sums are multiplicative over one-point joins**, for a weight of pairs that is
invariant under left translation and nonzero for finitely many partners of `1`. -/
theorem isBlockMultiplicative_clusterWeight (hinv : ∀ (g : Γ) e, f (e.map (g * ·)) = f e)
    (hfin : {h : Γ | f s(1, h) ≠ 0}.Finite) : IsBlockMultiplicative (clusterWeight f) where
  iso φ := clusterWeight_iso hinv φ
  point _ := clusterWeight_of_unique hinv
  join _ _ _ _ hAB hadj := clusterWeight_join hinv hfin hAB hadj

end SimpleGraph
