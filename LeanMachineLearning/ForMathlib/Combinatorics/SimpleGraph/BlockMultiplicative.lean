/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Sums over connected graphs of a weight that factorizes over blocks

Let `w` be a weight of finite graphs that is invariant under isomorphism and multiplicative over
one-point joins. Write `C n` for the sum of `w` over the connected graphs on `n` vertices and `S n`
for the sum over the graphs on `n` vertices that are connected and have no cut vertex. Then the
rooted series `R = ∑ n C n z ^ n / n!` satisfies
`R = z exp (∑ k ≥ 1, S (k + 1) R ^ k / k!)`.

This is the relation between the sums over connected and over two-connected graphs of Mayer's
theory of gases, and Husimi's enumeration of cacti.

## Main results

* `SimpleGraph.egf_connected_sum_eq_X_mul_exp`: the relation above.

## References

* J. E. Mayer, M. G. Mayer, *Statistical Mechanics*, Wiley, 1940, Chapter 13.
* K. Husimi, *Note on Mayer's theory of cluster integrals*, J. Chem. Phys. 18 (1950), 682-684.
* G. E. Uhlenbeck, G. W. Ford, *Lectures in Statistical Mechanics*, American Mathematical Society,
  1963.
-/

public section

open Finset PowerSeries TauCeti

namespace SimpleGraph

variable {R : Type*} [CommSemiring R]

/-- A weight of finite graphs that is invariant under isomorphism, equals `1` on a point and is
multiplicative over one-point joins. -/
structure IsBlockMultiplicative (w : ∀ (V : Type) [Finite V], SimpleGraph V → R) : Prop where
  /-- Isomorphic graphs have the same weight. -/
  iso : ∀ {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
    G ≃g H → w V G = w W H
  /-- A graph with one vertex has weight `1`. -/
  point : ∀ {V : Type} [Finite V] [Unique V] (G : SimpleGraph V), w V G = 1
  /-- If two sets of vertices meet in one vertex and no edge joins the rest of one to the rest of
  the other, then the weight of the union is the product of the weights. -/
  join : ∀ {V : Type} [Finite V] (G : SimpleGraph V) (A B : Set V) (v : V), A ∩ B = {v} →
    (∀ a ∈ A, ∀ b ∈ B, a ≠ v → b ≠ v → ¬G.Adj a b) →
    w ↥(A ∪ B : Set V) (G.induce (A ∪ B)) = w A (G.induce A) * w B (G.induce B)

variable {w : ∀ (V : Type) [Finite V], SimpleGraph V → R}

/-- The weight of a graph with petals: a set `A` of vertices and sets `B i`, each meeting `A` in one
vertex `r i`, whose other vertices have all their neighbours in `B i`. -/
private lemma IsBlockMultiplicative.petals (hw : IsBlockMultiplicative w) {V ι : Type}
    [Finite V] (G : SimpleGraph V) (A : Set V) (B : ι → Set V) (r : ι → V)
    (hA : ∀ i, B i ∩ A = {r i}) (hB : Pairwise fun i j ↦ B i ∩ B j ⊆ A)
    (hadj : ∀ i, ∀ b ∈ B i, b ≠ r i → ∀ a, G.Adj a b → a ∈ B i) (s : Finset ι) :
    w ↥(A ∪ ⋃ i ∈ s, B i : Set V) (G.induce (A ∪ ⋃ i ∈ s, B i)) =
      w A (G.induce A) * ∏ i ∈ s, w (B i) (G.induce (B i)) := by
  classical
  let W (S : Set V) : R := w S (G.induce S)
  change W _ = W A * ∏ i ∈ s, W (B i)
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hr : r j ∈ B j ∧ r j ∈ A := by
      have : r j ∈ B j ∩ A := by rw [hA]; rfl
      exact this
    have hinter : (A ∪ ⋃ i ∈ s, B i) ∩ B j = {r j} := by
      refine subset_antisymm (fun x ⟨hx, hxj⟩ ↦ ?_)
        (Set.singleton_subset_iff.2 ⟨.inl hr.2, hr.1⟩)
      have hxA : x ∈ A := by
        rcases hx with hx | hx
        · exact hx
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
        exact hB (fun h : i = j ↦ hj (h ▸ hi)) ⟨hxi, hxj⟩
      rw [← hA j]
      exact ⟨hxj, hxA⟩
    have hunion : (A ∪ ⋃ i ∈ insert j s, B i) = (A ∪ ⋃ i ∈ s, B i) ∪ B j := by
      rw [Finset.set_biUnion_insert, Set.union_comm (B j), Set.union_assoc]
    have h : W ((A ∪ ⋃ i ∈ s, B i) ∪ B j) = W (A ∪ ⋃ i ∈ s, B i) * W (B j) := by
      refine hw.join G _ _ (r j) hinter fun a ha b hb har hbr h ↦ har ?_
      have : a ∈ (A ∪ ⋃ i ∈ s, B i) ∩ B j := ⟨ha, hadj j b hb hbr a h⟩
      rwa [hinter] at this
    rw [hunion, h, ih, prod_insert hj, mul_assoc, mul_comm (W (B j))]

/-- Two partitions into connected sets with no edge between different parts are equal. -/
private lemma finpartition_eq_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {P Q : Finpartition (univ : Finset V)}
    (hP : ∀ a b, H.Adj a b → P.part a = P.part b) (hPc : ∀ B ∈ P.parts, (H.induce ↑B).Connected)
    (hQ : ∀ a b, H.Adj a b → Q.part a = Q.part b) (hQc : ∀ B ∈ Q.parts, (H.induce ↑B).Connected) :
    P = Q := by
  have key (P : Finpartition (univ : Finset V)) (hP : ∀ a b, H.Adj a b → P.part a = P.part b)
      (hPc : ∀ B ∈ P.parts, (H.induce ↑B).Connected) (a b : V) :
      b ∈ P.part a ↔ H.Reachable a b := by
    refine ⟨fun hb ↦ ?_, fun ⟨p⟩ ↦ ?_⟩
    · have := (hPc _ (P.part_mem.2 (mem_univ a))).preconnected
        ⟨a, P.mem_part (mem_univ a)⟩ ⟨b, hb⟩
      exact this.map (Embedding.induce (G := H) _).toHom
    · have : P.part a = P.part b := by
        induction p with
        | nil => rfl
        | cons h p ih => exact (hP _ _ h).trans (ih ⟨p⟩)
      exact this ▸ P.mem_part (mem_univ b)
  have hpart (a : V) : P.part a = Q.part a := by
    ext b
    rw [key P hP hPc, key Q hQ hQc]
  have hsub (P Q : Finpartition (univ : Finset V)) (h : ∀ a, P.part a = Q.part a) :
      P.parts ⊆ Q.parts := fun B hB ↦ by
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB ha, h]
    exact Q.part_mem.2 (mem_univ a)
  exact Finpartition.ext (subset_antisymm (hsub P Q hpart) (hsub Q P fun a ↦ (hpart a).symm))

/-! ### Splitting at the root -/

/-- The vertices of a part `B` of `V`, together with the root `none`, as vertices of `Option V`. -/
local notation "emb[" B "]" =>
  (Function.Embedding.optionMap (Function.Embedding.subtype fun x ↦ x ∈ (B : Finset _)))

/-- The graph obtained by joining the graphs `K B` at the root. -/
local notation "glue[" P ", " K "]" =>
  (⨆ B : (Finpartition.parts P), SimpleGraph.map emb[Subtype.val B] (K B))

variable {V : Type} [Fintype V] [DecidableEq V] {P : Finpartition (univ : Finset V)}

private lemma glue_adj {K : ∀ B : P.parts, SimpleGraph (Option B.val)} {x y : Option V} :
    glue[P, K].Adj x y ↔
      ∃ B : P.parts, ∃ a b, (K B).Adj a b ∧ emb[B.val] a = x ∧ emb[B.val] b = y := by
  simp only [iSup_adj, map_adj]

private lemma comap_glue (K : ∀ B : P.parts, SimpleGraph (Option B.val)) (B : P.parts) :
    glue[P, K].comap emb[B.val] = K B := by
  ext x y
  refine ⟨fun h ↦ ?_, fun h ↦ glue_adj.2 ⟨B, x, y, h, rfl, rfl⟩⟩
  obtain ⟨C, a, b, hab, ha, hb⟩ := glue_adj.1 h
  have hxy : x ≠ y := fun hxy ↦ (glue[P, K].ne_of_adj h) (by rw [hxy])
  have key (a : Option C.val) (x : Option B.val) (h : emb[C.val] a = emb[B.val] x) (hx : x ≠ none) :
      C = B := by
    obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    rcases a with _ | a
    · exact absurd h.symm (Option.some_ne_none _)
    have hau : a.val = u.val := Option.some_injective _ h
    exact Subtype.ext (P.eq_of_mem_parts C.property B.property a.property (hau ▸ u.property))
  have hCB : C = B := by
    rcases x with _ | x
    · exact key b y hb fun h ↦ hxy h.symm
    · exact key a _ ha (Option.some_ne_none _)
  subst hCB
  rwa [(emb[C.val]).injective ha, (emb[C.val]).injective hb] at hab

/-- A graph on a part and the root is connected, and stays so without the root. -/
local notation "Petal[" K "]" =>
  (And (SimpleGraph.Connected K) (SimpleGraph.Connected (SimpleGraph.comap some K)))

private lemma connected_glue {K : ∀ B : P.parts, SimpleGraph (Option B.val)}
    (hK : ∀ B, Petal[K B]) : glue[P, K].Connected := by
  have (x : Option V) : glue[P, K].Reachable none x := by
    rcases x with _ | u
    · exact .refl _
    let B : P.parts := ⟨P.part u, P.part_mem.2 (mem_univ u)⟩
    have h := (hK B).1.preconnected none (some ⟨u, P.mem_part (mem_univ u)⟩)
    exact h.map (⟨emb[B.val], fun h ↦ glue_adj.2 ⟨B, _, _, h, rfl, rfl⟩⟩ : K B →g glue[P, K])
  exact ⟨fun x y ↦ (this x).symm.trans (this y)⟩

private lemma part_eq_of_glue_adj {K : ∀ B : P.parts, SimpleGraph (Option B.val)} {u v : V}
    (h : (glue[P, K].comap some).Adj u v) : P.part u = P.part v := by
  obtain ⟨B, a, b, -, ha, hb⟩ := glue_adj.1 h
  rcases a with _ | a
  · exact absurd ha.symm (Option.some_ne_none _)
  rcases b with _ | b
  · exact absurd hb.symm (Option.some_ne_none _)
  obtain rfl : a.val = u := Option.some_injective _ ha
  obtain rfl : b.val = v := Option.some_injective _ hb
  rw [P.part_eq_of_mem B.property a.property, P.part_eq_of_mem B.property b.property]

private lemma connected_induce_glue {K : ∀ B : P.parts, SimpleGraph (Option B.val)}
    (hK : ∀ B, Petal[K B]) (B : Finset V) (hB : B ∈ P.parts) :
    ((glue[P, K].comap some).induce ↑B).Connected := by
  let f : (K ⟨B, hB⟩).comap some →g (glue[P, K].comap some).induce ↑B :=
    ⟨fun a ↦ ⟨a.val, a.property⟩, fun h ↦ glue_adj.2 ⟨⟨B, hB⟩, _, _, h, rfl, rfl⟩⟩
  exact (hK ⟨B, hB⟩).2.map f fun a ↦ ⟨⟨a.val, a.property⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- Every vertex reaches, without the root, a neighbour of the root. -/
private lemma exists_reachable_adj_none {G : SimpleGraph (Option V)} (hG : G.Connected) (u : V) :
    ∃ x, (G.comap some).Reachable u x ∧ G.Adj (some x) none := by
  have key {a b : Option V} (p : G.Walk a b) (hb : b = none) (u : V) (ha : a = some u) :
      ∃ x, (G.comap some).Reachable u x ∧ G.Adj (some x) none := by
    induction p generalizing u with
    | nil => exact absurd (ha.symm.trans hb) (Option.some_ne_none _)
    | @cons a c b h p ih =>
      subst ha
      rcases c with _ | c
      · exact ⟨u, .refl _, h⟩
      obtain ⟨x, hx, hadj⟩ := ih hb c rfl
      exact ⟨x, (show (G.comap some).Adj u c from h).reachable.trans hx, hadj⟩
  obtain ⟨p⟩ := hG.preconnected (some u) none
  exact key p rfl u rfl

omit [Fintype V] [DecidableEq V] in
/-- The graph induced on a component of the complement of the root, together with the root, is
connected, and stays so without the root. -/
private lemma petal_comap_component {G : SimpleGraph (Option V)} (hG : G.Connected) {B : Finset V}
    (hne : B.Nonempty) (hpart : ∀ {u : V}, u ∈ B → ∀ v, v ∈ B ↔ (G.comap some).Reachable u v) :
    Petal[G.comap emb[B]] := by
  set H := G.comap some with hH
  have hreach {u : V} (hu : u ∈ B) {v : V} (p : H.Walk u v) (hv : v ∈ B) :
      ((G.comap emb[B]).comap some).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    induction p with
    | nil => exact .refl _
    | @cons u c v h p ih =>
      have hc : c ∈ B := (hpart hu c).2 h.reachable
      exact (show ((G.comap emb[B]).comap some).Adj ⟨u, hu⟩ ⟨c, hc⟩ from h).reachable.trans
        (ih hc hv)
  obtain ⟨u, hu⟩ := hne
  have hconn : ((G.comap emb[B]).comap some).Connected :=
    have : Nonempty B := ⟨⟨u, hu⟩⟩
    ⟨fun a b ↦ by
      obtain ⟨p⟩ := (hpart a.property b.val).1 b.property
      exact hreach a.property p b.property⟩
  obtain ⟨x, hx, hadj⟩ := exists_reachable_adj_none hG u
  have hxB : x ∈ B := (hpart hu x).2 hx
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨none, fun y ↦ ?_⟩, hconn⟩
  rcases y with _ | y
  · exact .refl _
  refine (show (G.comap emb[B]).Adj none (some ⟨x, hxB⟩) from hadj.symm).reachable.trans ?_
  exact (hconn.preconnected ⟨x, hxB⟩ y).map
    (⟨some, fun h ↦ h⟩ : (G.comap emb[B]).comap some →g G.comap emb[B])

/-- A connected graph is the union at the root of the graphs it induces on the components of the
complement of the root. -/
private lemma exists_glue_eq {G : SimpleGraph (Option V)} (hG : G.Connected) :
    ∃ (P : Finpartition (univ : Finset V)) (K : ∀ B : P.parts, SimpleGraph (Option B.val)),
      (∀ B, Petal[K B]) ∧ glue[P, K] = G := by
  classical
  set H := G.comap some with hH
  set P := Finpartition.ofSetoid H.reachableSetoid with hP
  have hmem (u v : V) : v ∈ P.part u ↔ H.Reachable u v :=
    Finpartition.mem_part_ofSetoid_iff_rel
  have hpart {B : Finset V} (hB : B ∈ P.parts) {u : V} (hu : u ∈ B) (v : V) :
      v ∈ B ↔ H.Reachable u v := by
    rw [← P.part_eq_of_mem hB hu, hmem]
  refine ⟨P, fun B ↦ G.comap emb[B.val], fun B ↦ ?_, ?_⟩
  · exact petal_comap_component hG (P.nonempty_of_mem_parts B.property) (hpart B.property)
  · ext x y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨B, a, b, hab, rfl, rfl⟩ := glue_adj.1 h
      exact hab
    have key (u : V) (x y : Option V) (h : G.Adj x y)
        (hx : ∀ v, x = some v → H.Reachable u v) (hy : ∀ v, y = some v → H.Reachable u v) :
        glue[P, fun B ↦ G.comap emb[B.val]].Adj x y := by
      have hin (z : Option V) (hz : ∀ v, z = some v → H.Reachable u v) :
          ∃ a : Option (P.part u), emb[P.part u] a = z := by
        rcases z with _ | v
        · exact ⟨none, rfl⟩
        exact ⟨some ⟨v, (hmem u v).2 (hz v rfl)⟩, rfl⟩
      obtain ⟨a, rfl⟩ := hin x hx
      obtain ⟨b, rfl⟩ := hin y hy
      exact glue_adj.2 ⟨⟨P.part u, P.part_mem.2 (mem_univ u)⟩, a, b, h, rfl, rfl⟩
    rcases x with _ | u <;> rcases y with _ | v
    · exact absurd h (G.irrefl)
    · exact key v _ _ h (by simp) fun w hw ↦ Option.some_injective _ hw ▸ .refl _
    · exact key u _ _ h (fun w hw ↦ Option.some_injective _ hw ▸ .refl _) (by simp)
    · refine key u _ _ h (fun w hw ↦ Option.some_injective _ hw ▸ .refl _) fun w hw ↦ ?_
      exact Option.some_injective _ hw ▸ (show H.Adj u v from h).reachable

private lemma IsBlockMultiplicative.weight_glue (hw : IsBlockMultiplicative w)
    {K : ∀ B : P.parts, SimpleGraph (Option B.val)} :
    w (Option V) glue[P, K] = ∏ B : P.parts, w (Option B.val) (K B) := by
  classical
  set G := glue[P, K] with hG
  set S : P.parts → Set (Option V) := fun B ↦ Set.range emb[B.val] with hS
  have hmemS (B : P.parts) (u : V) : some u ∈ S B ↔ u ∈ B.val := by
    refine ⟨?_, fun h ↦ ⟨some ⟨u, h⟩, rfl⟩⟩
    rintro ⟨_ | a, ha⟩
    · exact absurd ha.symm (Option.some_ne_none _)
    exact Option.some_injective _ ha ▸ a.property
  have hcover : ({none} : Set (Option V)) ∪ ⋃ B ∈ (univ : Finset P.parts), S B = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rcases x with _ | u
    · exact .inl rfl
    exact .inr (Set.mem_iUnion₂.2 ⟨⟨P.part u, P.part_mem.2 (mem_univ u)⟩, mem_univ _,
      (hmemS _ _).2 (P.mem_part (mem_univ u))⟩)
  have h := hw.petals G {none} S (fun _ ↦ none)
    (fun B ↦ Set.inter_eq_right.2 (Set.singleton_subset_iff.2 ⟨none, rfl⟩))
    (fun B C hBC x ⟨hx, hx'⟩ ↦ ?_) (fun B x hx hx0 y hy ↦ ?_) univ
  · let W (T : Set (Option V)) : R := w T (G.induce T)
    change W _ = W {none} * ∏ B, W (S B) at h
    rw [hcover, show W Set.univ = w (Option V) G from hw.iso (induceUnivIso G),
      show W {none} = 1 from hw.point _, one_mul] at h
    refine h.trans (prod_congr rfl fun B _ ↦ hw.iso ?_)
    refine ⟨(Equiv.ofInjective _ (emb[B.val]).injective).symm, fun {a b} ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (Equiv.ofInjective _ (emb[B.val]).injective).surjective a
    obtain ⟨b, rfl⟩ := (Equiv.ofInjective _ (emb[B.val]).injective).surjective b
    simp only [Equiv.symm_apply_apply]
    exact (iff_of_eq (congrArg (fun L ↦ L.Adj a b) (comap_glue K B))).symm
  · rcases x with _ | u
    · rfl
    exact absurd (Subtype.ext (P.eq_of_mem_parts B.property C.property
      ((hmemS _ _).1 hx) ((hmemS _ _).1 hx')))
      hBC
  · rcases x with _ | u
    · exact absurd rfl hx0
    obtain ⟨C, a, b, -, ha, hb⟩ := glue_adj.1 hy
    have hCB : C = B := by
      rcases b with _ | b
      · exact absurd hb.symm (Option.some_ne_none _)
      obtain rfl : b.val = u := Option.some_injective _ hb
      exact Subtype.ext (P.eq_of_mem_parts C.property B.property b.property ((hmemS _ _).1 hx))
    exact hCB ▸ ha ▸ ⟨a, rfl⟩

/-! ### Splitting at the block of the root -/

private lemma reachable_comap_some {α : Type*} {G : SimpleGraph (Option α)} {x y : Option α}
    (p : G.Walk x y) (hp : none ∉ p.support) {a b : α} (ha : x = some a) (hb : y = some b) :
    (G.comap some).Reachable a b := by
  induction p generalizing a with
  | nil => exact Option.some_injective _ (ha.symm.trans hb) ▸ .refl _
  | @cons x c y h p ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hp
    subst ha
    obtain ⟨c', rfl⟩ := Option.ne_none_iff_exists'.1 fun hc ↦ hp.2 (hc ▸ p.start_mem_support)
    exact (show (G.comap some).Adj a c' from h).reachable.trans (ih hp.2 rfl hb)

private lemma not_isCutVertex_none {α : Type*} {G : SimpleGraph (Option α)}
    (hG : (G.comap some).Connected) : ¬G.IsCutVertex none := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨x, y, hx, hy, -, h⟩
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hy
  obtain ⟨p⟩ := hG.preconnected a b
  have := h (p.map (⟨some, fun h ↦ h⟩ : G.comap some →g G))
  simp [Walk.support_map] at this

/-- The embedding of the block of the root: the root and one vertex in each part. -/
private def rootEmb (r : ∀ B : P.parts, B.val) : Option P.parts ↪ Option V :=
  Function.Embedding.optionMap ⟨fun B ↦ (r B).val, fun B C h ↦
    Subtype.ext (P.eq_of_mem_parts B.property C.property (r B).property
      (show (r B).val ∈ C.val from
        (show (r B).val = (r C).val from h).symm ▸ (r C).property))⟩

/-- The vertices of a part, as vertices of `Option V`. -/
local notation "val[" B "]" =>
  (Function.Embedding.trans (Function.Embedding.subtype fun x ↦ x ∈ (B : Finset _))
    Function.Embedding.some)

/-- The graph with the graph `H` on the block of the root and the graph `K B` hanging on the vertex
of the part `B` in that block. -/
local notation "glue₂[" P ", " r ", " H ", " K "]" =>
  (SimpleGraph.map (rootEmb r) H ⊔
    ⨆ B : (Finpartition.parts P), SimpleGraph.map val[Subtype.val B] (K B))

/-- Connected, with no cut vertex. -/
local notation "TwoConn[" H "]" =>
  (And (SimpleGraph.Connected H) (Not (Exists (SimpleGraph.IsCutVertex H))))

section Glue

variable {r : ∀ B : P.parts, B.val} {H : SimpleGraph (Option P.parts)}
  {K : ∀ B : P.parts, SimpleGraph B.val}

private lemma glue₂_adj {x y : Option V} : glue₂[P, r, H, K].Adj x y ↔
    (∃ a b, H.Adj a b ∧ rootEmb r a = x ∧ rootEmb r b = y) ∨
      ∃ B : P.parts, ∃ a b, (K B).Adj a b ∧ val[B.val] a = x ∧ val[B.val] b = y := by
  simp only [sup_adj, iSup_adj, map_adj]

private lemma eq_root_of_mem_range {B : P.parts} {a : B.val} {x : Option P.parts}
    (h : rootEmb r x = some a.val) : x = some B ∧ a = r B := by
  rcases x with _ | C
  · exact absurd h.symm (Option.some_ne_none _)
  have hC : (r C).val = a.val := Option.some_injective _ h
  obtain rfl : C = B :=
    Subtype.ext (P.eq_of_mem_parts C.property B.property (r C).property (hC ▸ a.property))
  exact ⟨rfl, Subtype.ext hC.symm⟩

private lemma comap_rootEmb_glue₂ : glue₂[P, r, H, K].comap (rootEmb r) = H := by
  ext x y
  refine ⟨fun h ↦ ?_, fun h ↦ glue₂_adj.2 (.inl ⟨x, y, h, rfl, rfl⟩)⟩
  rcases glue₂_adj.1 h with ⟨a, b, hab, ha, hb⟩ | ⟨B, a, b, hab, ha, hb⟩
  · rwa [(rootEmb r).injective ha, (rootEmb r).injective hb] at hab
  obtain ⟨-, rfl⟩ := eq_root_of_mem_range ha.symm
  obtain ⟨-, rfl⟩ := eq_root_of_mem_range hb.symm
  exact absurd hab (K B).irrefl

private lemma comap_val_glue₂ (B : P.parts) : glue₂[P, r, H, K].comap val[B.val] = K B := by
  ext x y
  refine ⟨fun h ↦ ?_, fun h ↦ glue₂_adj.2 (.inr ⟨B, x, y, h, rfl, rfl⟩)⟩
  have hxy : x ≠ y := fun hxy ↦ glue₂[P, r, H, K].ne_of_adj h (by rw [hxy])
  rcases glue₂_adj.1 h with ⟨a, b, -, ha, hb⟩ | ⟨C, a, b, hab, ha, hb⟩
  · obtain ⟨-, hx⟩ := eq_root_of_mem_range ha
    obtain ⟨-, hy⟩ := eq_root_of_mem_range hb
    exact absurd (hx.trans hy.symm) hxy
  have ha' : a.val = x.val := Option.some_injective _ ha
  obtain rfl : C = B :=
    Subtype.ext (P.eq_of_mem_parts C.property B.property a.property (ha' ▸ x.property))
  rwa [(val[C.val]).injective ha, (val[C.val]).injective hb] at hab

private lemma connected_glue₂ [Nonempty V] (hH : TwoConn[H]) (hK : ∀ B, (K B).Connected) :
    And glue₂[P, r, H, K].Connected (glue₂[P, r, H, K].comap some).Connected := by
  let f : H →g glue₂[P, r, H, K] :=
    ⟨rootEmb r, fun h ↦ glue₂_adj.2 (.inl ⟨_, _, h, rfl, rfl⟩)⟩
  let part (u : V) : P.parts := ⟨P.part u, P.part_mem.2 (mem_univ u)⟩
  have hroot (u : V) : (glue₂[P, r, H, K].comap some).Reachable u (r (part u)).val := by
    let g : K (part u) →g glue₂[P, r, H, K].comap some :=
      ⟨fun a ↦ a.val, fun h ↦ glue₂_adj.2 (.inr ⟨_, _, _, h, rfl, rfl⟩)⟩
    exact ((hK (part u)).preconnected ⟨u, P.mem_part (mem_univ u)⟩ (r (part u))).map g
  have hroots (B C : P.parts) : (glue₂[P, r, H, K].comap some).Reachable (r B).val (r C).val := by
    obtain ⟨p, hp⟩ := (hH.1.preconnected (some B)
      (some C)).exists_walk_notMem_support_of_not_isCutVertex
      (fun h ↦ hH.2 ⟨none, h⟩) (Option.some_ne_none _) (Option.some_ne_none _)
    refine reachable_comap_some (p.map f) (fun h ↦ ?_) rfl rfl
    rw [Walk.support_map, List.mem_map] at h
    obtain ⟨x, hx, hx'⟩ := h
    exact hp ((rootEmb r).injective (a₂ := none) hx' ▸ hx)
  have hconn : (glue₂[P, r, H, K].comap some).Connected :=
    ⟨fun a b ↦ (hroot a).trans ((hroots _ _).trans (hroot b).symm)⟩
  have hnone (u : V) : glue₂[P, r, H, K].Reachable none (some u) := by
    refine ((hH.1.preconnected none (some (part u))).map f).trans ?_
    exact (hroot u).symm.map (⟨some, fun h ↦ h⟩ : glue₂[P, r, H, K].comap some →g _)
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨none, fun x ↦ ?_⟩, hconn⟩
  rcases x with _ | u
  exacts [.refl _, hnone u]

private lemma isBlock_range_rootEmb (hH : TwoConn[H]) :
    glue₂[P, r, H, K].IsBlock (Set.range (rootEmb r)) := by
  set G := glue₂[P, r, H, K] with hG
  let e : H ≃g G.induce (Set.range (rootEmb r)) :=
    ⟨Equiv.ofInjective _ (rootEmb r).injective, fun {a b} ↦
      iff_of_eq (congrArg (fun L : SimpleGraph _ ↦ L.Adj a b) comap_rootEmb_glue₂)⟩
  refine isBlock_iff.2 ⟨e.connected_iff.1 hH.1, fun v ↦ ?_, fun C hC hcut hsub ↦
    subset_antisymm hsub fun x hx ↦ by_contra fun hxr ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [e.isCutVertex_iff]
    exact fun h ↦ hH.2 ⟨v, h⟩
  rcases x with _ | u
  · exact hxr ⟨none, rfl⟩
  set B : P.parts := ⟨P.part u, P.part_mem.2 (mem_univ u)⟩ with hB
  have huB : u ∈ B.val := P.mem_part (mem_univ u)
  have hur : u ≠ (r B).val := fun h ↦ hxr ⟨some B, congrArg some h.symm⟩
  obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hC hcut hx
    (hsub ⟨none, rfl⟩) (a := some u) (x := some (r B).val)
    (by simpa using hur) (Option.some_ne_none _).symm
  have key {x y : Option V} (p : G.Walk x y) (a : V) (ha : x = some a) (haB : a ∈ B.val)
      (har : a ≠ (r B).val) (hy : y = none) : some (r B).val ∈ p.support := by
    induction p generalizing a with
    | nil => exact absurd (ha.symm.trans hy) (Option.some_ne_none _)
    | @cons x c y h p ih =>
      subst ha
      rcases glue₂_adj.1 h with ⟨x', y', -, hx', -⟩ | ⟨C, x', y', -, hx', hy'⟩
      · obtain ⟨-, h⟩ := eq_root_of_mem_range (B := B) (a := ⟨a, haB⟩) hx'
        exact absurd (congrArg Subtype.val h) har
      have hx'' : x'.val = a := Option.some_injective _ hx'
      obtain rfl : C = B :=
        Subtype.ext (P.eq_of_mem_parts C.property B.property x'.property (hx'' ▸ haB))
      refine List.mem_cons_of_mem _ ?_
      by_cases hyr : y'.val = (r B).val
      · exact (show c = some (r B).val from hy' ▸ congrArg some hyr) ▸ p.start_mem_support
      exact ih y'.val hy'.symm y'.property hyr hy
  exact (hp _ (key p u rfl huB hur rfl)).2 rfl

end Glue

/-- Two vertices of a block are not joined by a walk that avoids the edges inside the block. -/
private lemma IsBlock.not_reachable_deleteEdges_sym2 {α : Type*} {G : SimpleGraph α} {B : Set α}
    (hB : G.IsBlock B) {a b : α} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ¬(G.deleteEdges B.sym2).Reachable a b := by
  classical
  rintro ⟨q⟩
  set p := q.bypass.mapLe (G.deleteEdges_le B.sym2) with hp
  have hpath : p.IsPath := q.bypass_isPath.mapLe _
  have hconn : (G.induce (B ∪ {y | y ∈ p.support})).Connected :=
    induce_union_connected hB.connected.preconnected p.connected_induce_support.preconnected
      ⟨a, ha, p.start_mem_support⟩
  have hsub := hB.eq_of_subset hconn
    (hpath.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex ha hb)
    Set.subset_union_left
  have hmem : ∀ y ∈ q.bypass.support, y ∈ B := fun y hy ↦ by
    rw [hsub]
    exact .inr (by simpa [hp, Walk.support_mapLe_eq_support] using hy)
  cases hq : q.bypass with
  | nil => exact hab rfl
  | cons h r =>
    rw [hq] at hmem
    exact (deleteEdges_adj.1 h).2 (Set.mk_mem_sym2_iff.2
      ⟨hmem _ (by simp), hmem _ (List.mem_cons_of_mem _ r.start_mem_support)⟩)

/-- Every walk that ends in a set reaches it first by edges outside it. -/
private lemma exists_reachable_deleteEdges_sym2 {α : Type*} {G : SimpleGraph α} {B : Set α}
    {x y : α} (p : G.Walk x y) (hy : y ∈ B) :
    ∃ b ∈ B, b ∈ p.support ∧ (G.deleteEdges B.sym2).Reachable x b := by
  classical
  induction p with
  | nil => exact ⟨_, hy, by simp, .refl _⟩
  | @cons x c y h p ih =>
    by_cases hx : x ∈ B
    · exact ⟨x, hx, by simp, .refl _⟩
    obtain ⟨b, hb, hbs, hr⟩ := ih hy
    refine ⟨b, hb, List.mem_cons_of_mem _ hbs, Adj.reachable ?_ |>.trans hr⟩
    exact deleteEdges_adj.2 ⟨h, fun h' ↦ hx (Set.mk_mem_sym2_iff.1 h').1⟩

omit [Fintype V] [DecidableEq V] in
/-- The block of the root meets every branch in exactly one vertex, which is not the root. -/
private lemma exists_block_retraction {G : SimpleGraph (Option V)} [Nonempty V]
    (hG : G.Connected) (hG' : (G.comap some).Connected) :
    ∃ (B : Set (Option V)) (v : V → V), G.IsBlock B ∧ none ∈ B ∧ (∀ u, some (v u) ∈ B) ∧
      (∀ u, (G.deleteEdges B.sym2).Reachable (some u) (some (v u))) ∧
      (∀ u, ¬(G.deleteEdges B.sym2).Reachable (some u) none) ∧
      ∀ u, some u ∈ B → v u = u := by
  obtain ⟨B, hB, hnone⟩ := G.exists_isBlock_mem none
  obtain ⟨t, ht⟩ : ∃ t : V, some t ∈ B := by
    obtain ⟨u⟩ := ‹Nonempty V›
    obtain ⟨p⟩ := hG.preconnected none (some u)
    obtain ⟨w, hw⟩ : ∃ w, G.Adj none w := by
      cases p with
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨C, hC, hsub⟩ := hw.exists_isBlock_superset_pair
    have hCB : C = B := (not_isCutVertex_iff_existsUnique_isBlock_mem.1
      (not_isCutVertex_none hG')).unique ⟨hC, hsub (.inl rfl)⟩ ⟨hB, hnone⟩
    obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.1 hw.ne'
    exact ⟨t, hCB ▸ hsub (.inr rfl)⟩
  have hex (u : V) : ∃ w, some w ∈ B ∧ (G.deleteEdges B.sym2).Reachable (some u) (some w) := by
    obtain ⟨p⟩ := hG'.preconnected u t
    obtain ⟨b, hb, hbs, hr⟩ := exists_reachable_deleteEdges_sym2 (B := B)
      (p.map (⟨some, fun h ↦ h⟩ : G.comap some →g G)) ht
    have hb0 : b ≠ none := fun h ↦ by simp [h, Walk.support_map] at hbs
    obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 hb0
    exact ⟨w, hb, hr⟩
  choose v hvB hv using hex
  refine ⟨B, v, hB, hnone, hvB, hv, fun u h ↦ ?_, fun u hu ↦ ?_⟩
  · exact hB.not_reachable_deleteEdges_sym2 (hvB u) hnone (Option.some_ne_none _)
      ((hv u).symm.trans h)
  · by_contra h
    exact hB.not_reachable_deleteEdges_sym2 hu (hvB u)
      (fun h' ↦ h (Option.some_injective _ h').symm) (hv u)

/-- The partition of `V` given by the branches, with its roots. -/
private lemma exists_rooted_finpartition {G : SimpleGraph (Option V)} [Nonempty V]
    (hG : G.Connected) (hG' : (G.comap some).Connected) :
    ∃ (B : Set (Option V)) (P : Finpartition (univ : Finset V)) (r : ∀ C : P.parts, C.val),
      G.IsBlock B ∧ Set.range (rootEmb r) = B ∧
      (∀ a b, (G.deleteEdges B.sym2).Adj (some a) (some b) → P.part a = P.part b) ∧
      (∀ (C : P.parts) (a : V), a ∈ C.val →
        (G.deleteEdges B.sym2).Reachable (some a) (some (r C).val)) ∧
      ∀ u, ¬(G.deleteEdges B.sym2).Reachable (some u) none := by
  classical
  obtain ⟨B, v, hB, hnone, hvB, hv, hno, hfix⟩ := exists_block_retraction hG hG'
  set G' := G.deleteEdges B.sym2 with hG'def
  have huniq {a b : V} (ha : some a ∈ B) (hb : some b ∈ B) (h : G'.Reachable (some a) (some b)) :
      a = b := by
    by_contra hab
    exact hB.not_reachable_deleteEdges_sym2 ha hb (fun h ↦ hab (Option.some_injective _ h)) h
  set P := Finpartition.ofSetoid (Setoid.ker v) with hP
  have hmem (a b : V) : b ∈ P.part a ↔ v a = v b :=
    Finpartition.mem_part_ofSetoid_iff_rel
  have hpart (C : P.parts) {a : V} (ha : a ∈ C.val) (b : V) : b ∈ C.val ↔ v a = v b := by
    rw [← P.part_eq_of_mem C.property ha, hmem]
  have hroot (C : P.parts) : ∃ t ∈ C.val, some t ∈ B ∧ ∀ a ∈ C.val, v a = t := by
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts C.property
    refine ⟨v u, (hpart C hu _).2 (hfix _ (hvB u)).symm, hvB u, fun a ha ↦ ?_⟩
    exact ((hpart C hu a).1 ha).symm
  choose r hrC hrB hr using hroot
  refine ⟨B, P, fun C ↦ ⟨r C, hrC C⟩, hB, ?_, fun a b h ↦ ?_, fun C a ha ↦ ?_, hno⟩
  · refine subset_antisymm (Set.range_subset_iff.2 fun x ↦ ?_) fun x hx ↦ ?_
    · rcases x with _ | C
      exacts [hnone, hrB C]
    rcases x with _ | u
    · exact ⟨none, rfl⟩
    let C : P.parts := ⟨P.part u, P.part_mem.2 (mem_univ u)⟩
    refine ⟨some C, congrArg some ?_⟩
    exact (hr C u (P.mem_part (mem_univ u))).symm.trans (hfix u hx)
  · have : v a = v b := huniq (hvB a) (hvB b)
      ((hv a).symm.trans (h.reachable.trans (hv b)))
    exact P.part_eq_of_mem (P.part_mem.2 (mem_univ a)) ((hmem a b).2 this) ▸ rfl
  · change (G.deleteEdges B.sym2).Reachable (some a) (some (r C))
    rw [← hr C a ha]
    exact hv a

/-- A branch is connected. -/
private lemma connected_comap_val {G : SimpleGraph (Option V)} {B : Set (Option V)}
    {C : P.parts}
    (hadj : ∀ a b, (G.deleteEdges B.sym2).Adj (some a) (some b) → P.part a = P.part b) (t : C.val)
    (hreach : ∀ a ∈ C.val, (G.deleteEdges B.sym2).Reachable (some a) (some t.val))
    (hno : ∀ u, ¬(G.deleteEdges B.sym2).Reachable (some u) none) :
    (G.comap val[C.val]).Connected := by
  have key {x y : Option V} (p : (G.deleteEdges B.sym2).Walk x y) (a b : V) (ha : x = some a)
      (hb : y = some b) (haC : a ∈ C.val) :
      ∃ hbC : b ∈ C.val, (G.comap val[C.val]).Reachable ⟨a, haC⟩ ⟨b, hbC⟩ := by
    induction p generalizing a with
    | nil =>
      obtain rfl : a = b := Option.some_injective _ (ha.symm.trans hb)
      exact ⟨haC, .refl _⟩
    | @cons x c y h p ih =>
      subst ha
      obtain ⟨c', rfl⟩ := Option.ne_none_iff_exists'.1 fun hc : c = none ↦
        hno a (hc ▸ h.reachable)
      have hc : c' ∈ C.val := by
        rw [← P.part_eq_of_mem C.property haC, hadj a c' h]
        exact P.mem_part (mem_univ c')
      obtain ⟨hbC, hr⟩ := ih c' rfl hb hc
      exact ⟨hbC, (show (G.comap val[C.val]).Adj ⟨a, haC⟩ ⟨c', hc⟩ from
        (deleteEdges_adj.1 h).1).reachable.trans hr⟩
  have : Nonempty C.val := ⟨t⟩
  refine ⟨fun a b ↦ ?_⟩
  have h (a : C.val) : (G.comap val[C.val]).Reachable a t := by
    obtain ⟨p⟩ := hreach a.val a.property
    exact (key p _ _ rfl rfl a.property).2
  exact (h a).trans (h b).symm

private lemma exists_glue₂_eq {G : SimpleGraph (Option V)} [Nonempty V] (hG : G.Connected)
    (hG' : (G.comap some).Connected) :
    ∃ (P : Finpartition (univ : Finset V)) (r : ∀ C : P.parts, C.val)
      (H : SimpleGraph (Option P.parts)) (K : ∀ C : P.parts, SimpleGraph C.val),
      TwoConn[H] ∧ (∀ C, (K C).Connected) ∧ glue₂[P, r, H, K] = G := by
  classical
  obtain ⟨B, P, r, hB, hrange, hadj, hreach, hno⟩ := exists_rooted_finpartition hG hG'
  have hmemB (x : Option V) : x ∈ B ↔ ∃ a, rootEmb r a = x := by rw [← hrange, Set.mem_range]
  refine ⟨P, r, G.comap (rootEmb r), fun C ↦ G.comap val[C.val], ?_, fun C ↦ ?_, ?_⟩
  · obtain ⟨e⟩ : Nonempty (G.comap (rootEmb r) ≃g G.induce B) := by
      rw [← hrange]
      exact ⟨⟨Equiv.ofInjective _ (rootEmb r).injective, Iff.rfl⟩⟩
    refine ⟨e.connected_iff.2 hB.connected, fun ⟨v, h⟩ ↦ ?_⟩
    exact hB.not_isCutVertex (e v) (e.isCutVertex_iff.2 h)
  · exact connected_comap_val hadj (r C) (hreach C) hno
  · ext x y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases glue₂_adj.1 h with ⟨a, b, hab, rfl, rfl⟩ | ⟨C, a, b, hab, rfl, rfl⟩
      exacts [hab, hab]
    by_cases hxy : x ∈ B ∧ y ∈ B
    · obtain ⟨a, rfl⟩ := (hmemB x).1 hxy.1
      obtain ⟨b, rfl⟩ := (hmemB y).1 hxy.2
      exact glue₂_adj.2 (.inl ⟨a, b, h, rfl, rfl⟩)
    have h' : (G.deleteEdges B.sym2).Adj x y :=
      deleteEdges_adj.2 ⟨h, fun h' ↦ hxy (Set.mk_mem_sym2_iff.1 h')⟩
    have hnoneB : none ∈ B := (hmemB _).2 ⟨none, rfl⟩
    rcases x with _ | a <;> rcases y with _ | b
    · exact absurd h G.irrefl
    · exact absurd h'.symm.reachable (hno b)
    · exact absurd h'.reachable (hno a)
    set C : P.parts := ⟨P.part a, P.part_mem.2 (mem_univ a)⟩ with hC
    have haC : a ∈ C.val := P.mem_part (mem_univ a)
    have hbC : b ∈ C.val := by
      change b ∈ P.part a
      rw [hadj a b h']
      exact P.mem_part (mem_univ b)
    exact glue₂_adj.2 (.inr ⟨C, ⟨a, haC⟩, ⟨b, hbC⟩, h, rfl, rfl⟩)

private lemma glue₂_parts {r : ∀ C : P.parts, C.val} {H : SimpleGraph (Option P.parts)}
    {K : ∀ C : P.parts, SimpleGraph C.val} (hK : ∀ C, (K C).Connected) :
    let H₀ := (glue₂[P, r, H, K].deleteEdges (Set.range (rootEmb r)).sym2).comap some
    (∀ a b, H₀.Adj a b → P.part a = P.part b) ∧ ∀ C ∈ P.parts, (H₀.induce ↑C).Connected := by
  intro H₀
  refine ⟨fun a b h ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨h, hout⟩ := deleteEdges_adj.1 h
    rcases glue₂_adj.1 h with ⟨x, y, -, hx, hy⟩ | ⟨C, x, y, -, hx, hy⟩
    · have : s(some a, some b) ∈ (Set.range (rootEmb r)).sym2 :=
        Set.mk_mem_sym2_iff.2 ⟨Set.mem_range.2 ⟨x, hx⟩, Set.mem_range.2 ⟨y, hy⟩⟩
      exact absurd this hout
    obtain rfl : x.val = a := Option.some_injective _ hx
    obtain rfl : y.val = b := Option.some_injective _ hy
    rw [P.part_eq_of_mem C.property x.property, P.part_eq_of_mem C.property y.property]
  let f : K ⟨C, hC⟩ →g H₀.induce ↑C :=
    ⟨fun a ↦ ⟨a.val, a.property⟩, fun {a b} h ↦ deleteEdges_adj.2
      ⟨glue₂_adj.2 (.inr ⟨⟨C, hC⟩, a, b, h, rfl, rfl⟩), fun h' ↦ ?_⟩⟩
  · exact (hK ⟨C, hC⟩).map f fun a ↦ ⟨⟨a.val, a.property⟩, rfl⟩
  obtain ⟨⟨x, hx⟩, y, hy⟩ := Set.mk_mem_sym2_iff.1 h'
  obtain ⟨-, ha⟩ := eq_root_of_mem_range hx
  obtain ⟨-, hb⟩ := eq_root_of_mem_range hy
  exact h.ne (ha.trans hb.symm)

private lemma glue₂_injective [Nonempty V] {P Q : Finpartition (univ : Finset V)}
    {r : ∀ C : P.parts, C.val} {H : SimpleGraph (Option P.parts)}
    {K : ∀ C : P.parts, SimpleGraph C.val} {s : ∀ C : Q.parts, C.val}
    {H' : SimpleGraph (Option Q.parts)} {K' : ∀ C : Q.parts, SimpleGraph C.val}
    (hH : TwoConn[H]) (hK : ∀ C, (K C).Connected) (hH' : TwoConn[H'])
    (hK' : ∀ C, (K' C).Connected) (h : glue₂[P, r, H, K] = glue₂[Q, s, H', K']) :
    (⟨P, r, H, K⟩ : Σ P : Finpartition (univ : Finset V), (∀ C : P.parts, C.val) ×
      SimpleGraph (Option P.parts) × ∀ C : P.parts, SimpleGraph C.val) = ⟨Q, s, H', K'⟩ := by
  have hrange : Set.range (rootEmb r) = Set.range (rootEmb s) := by
    refine (not_isCutVertex_iff_existsUnique_isBlock_mem.1
      (not_isCutVertex_none (connected_glue₂ (r := r) hH hK).2)).unique
      ⟨isBlock_range_rootEmb hH, ⟨none, rfl⟩⟩ ⟨?_, ⟨none, rfl⟩⟩
    rw [h]
    exact isBlock_range_rootEmb hH'
  obtain rfl : P = Q := by
    have h1 := glue₂_parts (r := r) (H := H) hK
    have h2 := glue₂_parts (r := s) (H := H') hK'
    rw [← hrange, ← h] at h2
    exact finpartition_eq_of_connected h1.1 h1.2 h2.1 h2.2
  obtain rfl : r = s := funext fun C ↦ by
    obtain ⟨x, hx⟩ : some (r C).val ∈ Set.range (rootEmb s) := hrange ▸ ⟨some C, rfl⟩
    exact (eq_root_of_mem_range hx).2
  obtain rfl : H = H' := by
    rw [← comap_rootEmb_glue₂ (r := r) (H := H) (K := K), h, comap_rootEmb_glue₂]
  obtain rfl : K = K' := funext fun C ↦ by
    rw [← comap_val_glue₂ (r := r) (H := H) (K := K) C, h, comap_val_glue₂]
  rfl

private lemma IsBlockMultiplicative.weight_glue₂ (hw : IsBlockMultiplicative w)
    {r : ∀ C : P.parts, C.val} {H : SimpleGraph (Option P.parts)}
    {K : ∀ C : P.parts, SimpleGraph C.val} :
    w (Option V) glue₂[P, r, H, K] =
      w (Option P.parts) H * ∏ C : P.parts, w C.val (K C) := by
  classical
  set G := glue₂[P, r, H, K] with hG
  set A := Set.range (rootEmb r) with hA
  set S : P.parts → Set (Option V) := fun C ↦ Set.range val[C.val] with hS
  have hmemS (C : P.parts) (x : Option V) : x ∈ S C ↔ ∃ a ∈ C.val, some a = x :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨a.val, a.property, ha⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩
  have hcover : A ∪ ⋃ C ∈ (univ : Finset P.parts), S C = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rcases x with _ | u
    · exact .inl ⟨none, rfl⟩
    exact .inr (Set.mem_iUnion₂.2 ⟨⟨P.part u, P.part_mem.2 (mem_univ u)⟩, mem_univ _,
      (hmemS _ _).2 ⟨u, P.mem_part (mem_univ u), rfl⟩⟩)
  have h := hw.petals G A S (fun C ↦ some (r C).val) (fun C ↦ ?_) (fun C D hCD x ⟨hx, hx'⟩ ↦ ?_)
    (fun C x hx hx0 y hy ↦ ?_) univ
  · let W (T : Set (Option V)) : R := w T (G.induce T)
    change W _ = W A * ∏ C, W (S C) at h
    have hWA : W A = w (Option P.parts) H := hw.iso (G := G.induce A) (H := H)
      ⟨(Equiv.ofInjective _ (rootEmb r).injective).symm, fun {a b} ↦ by
        obtain ⟨a, rfl⟩ := (Equiv.ofInjective _ (rootEmb r).injective).surjective a
        obtain ⟨b, rfl⟩ := (Equiv.ofInjective _ (rootEmb r).injective).surjective b
        simp only [Equiv.symm_apply_apply]
        exact (iff_of_eq (congrArg (fun L ↦ L.Adj a b) comap_rootEmb_glue₂)).symm⟩
    rw [hcover, show W Set.univ = w (Option V) G from hw.iso (induceUnivIso G), hWA] at h
    refine h.trans (congrArg _ (prod_congr rfl fun C _ ↦ hw.iso (G := G.induce (S C)) (H := K C)
      ⟨(Equiv.ofInjective _ (val[C.val]).injective).symm, fun {a b} ↦ ?_⟩))
    obtain ⟨a, rfl⟩ := (Equiv.ofInjective _ (val[C.val]).injective).surjective a
    obtain ⟨b, rfl⟩ := (Equiv.ofInjective _ (val[C.val]).injective).surjective b
    simp only [Equiv.symm_apply_apply]
    exact (iff_of_eq (congrArg (fun L ↦ L.Adj a b) (comap_val_glue₂ C))).symm
  · refine subset_antisymm (fun x ⟨hx, y, hy⟩ ↦ ?_) (Set.singleton_subset_iff.2
      ⟨(hmemS _ _).2 ⟨_, (r C).property, rfl⟩, some C, rfl⟩)
    obtain ⟨a, ha, rfl⟩ := (hmemS _ _).1 hx
    obtain ⟨-, h⟩ := eq_root_of_mem_range (B := C) (a := ⟨a, ha⟩) hy
    exact congrArg (some ∘ Subtype.val) h
  · obtain ⟨a, ha, rfl⟩ := (hmemS _ _).1 hx
    obtain ⟨b, hb, h⟩ := (hmemS _ _).1 hx'
    obtain rfl := Option.some_injective _ h
    exact absurd (Subtype.ext (P.eq_of_mem_parts C.property D.property ha hb)) hCD
  · obtain ⟨a, ha, rfl⟩ := (hmemS _ _).1 hx
    have har : a ≠ (r C).val := fun h ↦ hx0 (congrArg some h)
    rcases glue₂_adj.1 hy with ⟨c, d, -, -, hd⟩ | ⟨D, c, d, -, hc, hd⟩
    · exact absurd (congrArg Subtype.val (eq_root_of_mem_range (B := C) (a := ⟨a, ha⟩) hd).2) har
    have hd' : d.val = a := Option.some_injective _ hd
    obtain rfl : D = C :=
      Subtype.ext (P.eq_of_mem_parts D.property C.property d.property (hd' ▸ ha))
    exact (hmemS _ _).2 ⟨c.val, c.property, hc⟩

/-! ### Sums over graphs -/

private lemma IsBlockMultiplicative.sum_relabel (hw : IsBlockMultiplicative w) {α β : Type}
    [Finite α] [Finite β] (e : α ≃ β) {s : Finset (SimpleGraph α)} {t : Finset (SimpleGraph β)}
    (h : ∀ G, G ∈ s ↔ G.comap e.symm ∈ t) : ∑ G ∈ s, w α G = ∑ H ∈ t, w β H :=
  sum_equiv e.simpleGraph h fun G _ ↦ hw.iso (Iso.comap e.symm G).symm

open scoped Classical in
/-- The sum over the connected graphs on a finite type depends only on its cardinality. -/
private lemma IsBlockMultiplicative.sum_connected (hw : IsBlockMultiplicative w) {α : Type}
    [Fintype α] [DecidableEq α] :
    ∑ G : SimpleGraph α with G.Connected, w α G =
      ∑ G : SimpleGraph (Fin (Fintype.card α)) with G.Connected, w _ G :=
  hw.sum_relabel (Fintype.equivFin α) fun G ↦ by
    simp only [mem_filter, mem_univ, true_and,
      (Iso.comap (Fintype.equivFin α).symm G).connected_iff]

open scoped Classical in
private lemma IsBlockMultiplicative.sum_twoConnected (hw : IsBlockMultiplicative w) {α : Type}
    [Fintype α] [DecidableEq α] {n : ℕ} (hn : Fintype.card α = n) :
    ∑ G : SimpleGraph α with TwoConn[G], w α G =
      ∑ G : SimpleGraph (Fin n) with TwoConn[G], w _ G := by
  let e := Fintype.equivFinOfCardEq hn
  refine hw.sum_relabel e fun G ↦ ?_
  let i := Iso.comap e.symm G
  have h : (∃ v, (G.comap e.symm).IsCutVertex v) ↔ ∃ v, G.IsCutVertex v :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv.map i⟩, fun ⟨v, hv⟩ ↦ ⟨_, hv.map i.symm⟩⟩
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr i.connected_iff.symm (not_congr h.symm)

open scoped Classical in
private lemma IsBlockMultiplicative.sum_petal (hw : IsBlockMultiplicative w) {α : Type}
    [Fintype α] [DecidableEq α] :
    ∑ G : SimpleGraph (Option α) with Petal[G], w _ G =
      ∑ G : SimpleGraph (Option (Fin (Fintype.card α))) with Petal[G], w _ G := by
  let e := Fintype.equivFin α
  refine hw.sum_relabel e.optionCongr fun G ↦ ?_
  have h : (G.comap e.optionCongr.symm).comap some = (G.comap some).comap e.symm := rfl
  simp only [mem_filter, mem_univ, true_and, h,
    (Iso.comap e.optionCongr.symm G).connected_iff, (Iso.comap e.symm (G.comap some)).connected_iff]

open scoped Classical in
/-- The connected graphs on `V` and a root, by the branches at the root. -/
private lemma IsBlockMultiplicative.sum_connected_option (hw : IsBlockMultiplicative w) :
    ∑ G : SimpleGraph (Option V) with G.Connected, w _ G =
      blockProductSum (fun k ↦ ∑ G : SimpleGraph (Option (Fin k)) with Petal[G], w _ G)
        (Fintype.card V) := by
  rw [← card_univ, ← Finset.sum_finpartition_prod_eq_blockProductSum]
  have h (P : Finpartition (univ : Finset V)) :
      ∏ B ∈ P.parts, ∑ G : SimpleGraph (Option (Fin #B)) with Petal[G], w _ G =
        ∑ K ∈ Fintype.piFinset fun B : P.parts ↦
          ({K : SimpleGraph (Option B.val) | Petal[K]} : Finset _), w (Option V) glue[P, K] := by
    rw [← prod_coe_sort]
    simp only [hw.weight_glue]
    rw [← prod_univ_sum (fun B : P.parts ↦ ({K : SimpleGraph (Option B.val) | Petal[K]} : Finset _))
      fun B K ↦ w _ K]
    refine prod_congr rfl fun B _ ↦ ?_
    rw [hw.sum_petal (α := B.val), Fintype.card_coe]
  simp only [h]
  rw [sum_sigma']
  symm
  refine sum_bij (fun x _ ↦ glue[x.1, x.2]) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    (fun G hG ↦ ?_) fun _ _ ↦ rfl
  · simp only [mem_sigma, mem_univ, Fintype.mem_piFinset, mem_filter, true_and] at hx ⊢
    exact connected_glue hx
  · obtain ⟨P, K⟩ := x
    obtain ⟨Q, L⟩ := y
    simp only [mem_sigma, mem_univ, Fintype.mem_piFinset, mem_filter, true_and] at hx hy
    have h2 (a b : V) (h : (glue[P, K].comap some).Adj a b) : Q.part a = Q.part b :=
      part_eq_of_glue_adj (K := L) (hxy ▸ h)
    have h3 (B : Finset V) (hB : B ∈ Q.parts) : ((glue[P, K].comap some).induce ↑B).Connected :=
      hxy ▸ connected_induce_glue hy B hB
    obtain rfl : P = Q := finpartition_eq_of_connected (fun _ _ ↦ part_eq_of_glue_adj)
      (connected_induce_glue hx) h2 h3
    obtain rfl : K = L := funext fun B ↦ by
      rw [← comap_glue K B, ← comap_glue L B]
      exact congrArg _ hxy
    rfl
  · obtain ⟨P, K, hK, h⟩ := exists_glue_eq (mem_filter.1 hG).2
    exact ⟨⟨P, K⟩, by simpa only [mem_sigma, mem_univ, Fintype.mem_piFinset, mem_filter,
      true_and] using hK, h⟩

open scoped Classical in
/-- The graphs with a given partition into branches: a two-connected graph on the block of the
root, and on each branch a vertex and a connected graph. -/
private lemma IsBlockMultiplicative.sum_glue₂ (hw : IsBlockMultiplicative w)
    (P : Finpartition (univ : Finset V)) :
    ∑ x ∈ (univ : Finset (∀ C : P.parts, C.val)) ×ˢ
        (({H : SimpleGraph (Option P.parts) | TwoConn[H]} : Finset _) ×ˢ
          Fintype.piFinset fun C : P.parts ↦
            ({K : SimpleGraph C.val | K.Connected} : Finset _)),
        w (Option V) glue₂[P, x.1, x.2.1, x.2.2] =
      (∑ H : SimpleGraph (Fin (#P.parts + 1)) with TwoConn[H], w _ H) *
        ∏ B ∈ P.parts, (#B : R) * ∑ K : SimpleGraph (Fin #B) with K.Connected, w _ K := by
  simp only [hw.weight_glue₂]
  simp only [sum_product, ← mul_sum, ← sum_mul]
  rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod,
    ← prod_univ_sum (fun C : P.parts ↦ ({K : SimpleGraph C.val | K.Connected} : Finset _))
      fun C K ↦ w _ K,
    ← prod_coe_sort P.parts fun B ↦ (#B : R) *
      ∑ K : SimpleGraph (Fin #B) with K.Connected, w _ K]
  rw [← prod_mul_distrib,
    hw.sum_twoConnected (α := Option P.parts) (n := #P.parts + 1) (by simp)]
  refine congrArg _ (prod_congr rfl fun C _ ↦ ?_)
  rw [hw.sum_connected (α := C.val), Fintype.card_coe]

open scoped Classical in
/-- The graphs on `V` and a root that stay connected without the root, by the block of the root. -/
private lemma IsBlockMultiplicative.sum_petal_option (hw : IsBlockMultiplicative w) :
    ∑ G : SimpleGraph (Option V) with Petal[G], w _ G =
      ∑ P : Finpartition (univ : Finset V),
        (if #P.parts = 0 then 0
          else ∑ H : SimpleGraph (Fin (#P.parts + 1)) with TwoConn[H], w _ H) *
          ∏ B ∈ P.parts, (#B : R) * ∑ K : SimpleGraph (Fin #B) with K.Connected, w _ K := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    rw [sum_eq_zero fun G hG ↦ ?_, sum_eq_zero fun P _ ↦ ?_]
    · have : P.parts = ∅ := eq_empty_of_forall_notMem fun B hB ↦
        (P.nonempty_of_mem_parts hB).ne_empty (eq_empty_of_isEmpty B)
      simp [this]
    · exact isEmptyElim (mem_filter.1 hG).2.2.nonempty.some
  | inr h =>
    have hne (P : Finpartition (univ : Finset V)) : #P.parts ≠ 0 := by
      obtain ⟨u⟩ := h
      exact card_ne_zero.2 ⟨_, P.part_mem.2 (mem_univ u)⟩
    simp only [hne, ite_false, ← hw.sum_glue₂]
    rw [sum_sigma']
    symm
    refine sum_bij (fun x _ ↦ glue₂[x.1, x.2.1, x.2.2.1, x.2.2.2]) (fun x hx ↦ ?_)
      (fun x hx y hy hxy ↦ ?_) (fun G hG ↦ ?_) fun _ _ ↦ rfl
    · simp only [mem_sigma, mem_univ, mem_product, Fintype.mem_piFinset, mem_filter,
        true_and] at hx ⊢
      exact connected_glue₂ hx.1 hx.2
    · simp only [mem_sigma, mem_univ, mem_product, Fintype.mem_piFinset, mem_filter,
        true_and] at hx hy
      exact glue₂_injective hx.1 hx.2 hy.1 hy.2 hxy
    · obtain ⟨P, r, H, K, hH, hK, he⟩ :=
        exists_glue₂_eq (mem_filter.1 hG).2.1 (mem_filter.1 hG).2.2
      refine ⟨⟨P, r, H, K⟩, ?_, he⟩
      simp only [mem_sigma, mem_univ, mem_product, Fintype.mem_piFinset, mem_filter, true_and]
      exact ⟨hH, hK⟩

open scoped Classical in
/-- **Husimi-Mayer.** Let `w` be a graph weight that is multiplicative over one-point joins, and
`R = ∑ n C n z ^ n / n!` the series of its sums `C n` over the connected graphs on `n` vertices.
Then `R = z exp (∑ k ≥ 1, S (k + 1) R ^ k / k!)`, where `S n` is the sum of `w` over the graphs on
`n` vertices that are connected and have no cut vertex. -/
theorem egf_connected_sum_eq_X_mul_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    {w : ∀ (V : Type) [Finite V], SimpleGraph V → R} (hw : IsBlockMultiplicative w) :
    egf (fun n ↦ (n : R) * ∑ G : SimpleGraph (Fin n) with G.Connected, w _ G) =
      X * (PowerSeries.exp R).subst ((egf fun k ↦ if k = 0 then 0
          else ∑ H : SimpleGraph (Fin (k + 1)) with H.Connected ∧ ¬∃ v, H.IsCutVertex v,
            w _ H).subst
        (egf fun n ↦ (n : R) * ∑ G : SimpleGraph (Fin n) with G.Connected, w _ G)) := by
  set c : ℕ → R := fun k ↦ ∑ G : SimpleGraph (Option (Fin k)) with Petal[G], w _ G with hc
  have hc0 : c 0 = 0 :=
    sum_eq_zero fun G hG ↦ isEmptyElim (mem_filter.1 hG).2.2.nonempty.some
  have hconn (m : ℕ) : ∑ G : SimpleGraph (Fin (m + 1)) with G.Connected, w _ G =
      blockProductSum c m := by
    have h := hw.sum_connected_option (V := Fin m)
    rw [Fintype.card_fin] at h
    rw [← h]
    refine hw.sum_relabel (finSuccEquiv m) fun G ↦ ?_
    simp only [mem_filter, mem_univ, true_and, (Iso.comap (finSuccEquiv m).symm G).connected_iff]
  have hcomp : egf c = (egf fun k ↦ if k = 0 then 0
        else ∑ H : SimpleGraph (Fin (k + 1)) with H.Connected ∧ ¬∃ v, H.IsCutVertex v,
          w _ H).subst
      (egf fun n ↦ (n : R) * ∑ G : SimpleGraph (Fin n) with G.Connected, w _ G) := by
    rw [← egf_sum_finpartition_eq_subst _ _ (by simp)]
    exact congrArg egf (funext fun m ↦ hw.sum_petal_option)
  rw [← hcomp, ← egf_blockProductSum c hc0]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_egf, coeff_egf, hconn, ← mul_assoc]
    congr 1
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp

end SimpleGraph
