/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BlockMultiplicative
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The Mayer expansion of a finite gas

For activities `u : Λ → R` and a pair weight `f : Sym2 Λ → R` on a finite set, the weight of a graph
`G` is the sum over the placements `x` of its vertices in `Λ` of the product of the activities of
the points and of `f` over the edges. The exponential generating function of the sum of the weights
of all graphs is the exponential of that of the connected graphs. The sum over all graphs is the
sum over placements of the product of `1 + f` over all pairs of vertices.

## Main results

* `SimpleGraph.sum_eq_sum_finpartition`: a sum over graphs is a sum over partitions of the vertices
  and connected graphs on the parts.
* `SimpleGraph.sum_prod_edgeSet_eq_prod_one_add`: the sum over all graphs of the edge products.
* `SimpleGraph.egf_mayer_eq_exp`: the Mayer expansion.
* `SimpleGraph.sum_marked_gas_eq`: the cluster expansion of a partition polynomial marked by a
  function of the points.
* `SimpleGraph.X_mul_derivative_gas`: the cluster expansion of the logarithmic derivative of the
  partition polynomial of a lattice gas.

## References

* J. E. Mayer, M. G. Mayer, *Statistical Mechanics*, Wiley, 1940, Chapter 13.
-/

public section

open Finset TauCeti PowerSeries

namespace SimpleGraph

variable {R : Type*}

section Partition

variable {V : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

/-- The graph made of the graphs `K B` on the parts `B` of a partition. -/
local notation "glue[" P ", " K "]" =>
  (⨆ B : Finpartition.parts P, SimpleGraph.map (Function.Embedding.subtype _) (K B))

variable {P : Finpartition (univ : Finset V)} {K : ∀ B : P.parts, SimpleGraph B.val}

private lemma glue_adj {a b : V} : glue[P, K].Adj a b ↔
    ∃ B : P.parts, ∃ x y : B.val, (K B).Adj x y ∧ x.val = a ∧ y.val = b := by
  simp only [iSup_adj, map_adj]
  exact Iff.rfl

private lemma comap_val_glue (B : P.parts) : glue[P, K].comap Subtype.val = K B := by
  ext x y
  refine ⟨fun h ↦ ?_, fun h ↦ glue_adj.2 ⟨B, x, y, h, rfl, rfl⟩⟩
  obtain ⟨C, a, b, hab, ha, hb⟩ := glue_adj.1 h
  obtain rfl : C = B := Subtype.ext
    (P.disjoint.elim_finset C.property B.property a.val a.property (ha ▸ x.property))
  obtain rfl : a = x := Subtype.ext ha
  obtain rfl : b = y := Subtype.ext hb
  exact hab

private lemma part_eq_of_glue_adj' {a b : V} (h : glue[P, K].Adj a b) : P.part a = P.part b := by
  obtain ⟨B, x, y, -, rfl, rfl⟩ := glue_adj.1 h
  rw [P.part_eq_of_mem B.property x.property, P.part_eq_of_mem B.property y.property]

private lemma exists_glue_eq' (G : SimpleGraph V) :
    ∃ (P : Finpartition (univ : Finset V)) (K : ∀ B : P.parts, SimpleGraph B.val),
      (∀ B, (K B).Connected) ∧ glue[P, K] = G := by
  classical
  set P := Finpartition.ofSetoid G.reachableSetoid with hP
  have hmem (a b : V) : b ∈ P.part a ↔ G.Reachable a b :=
    Finpartition.mem_part_ofSetoid_iff_rel
  have hsupp (B : P.parts) : ∃ c : G.ConnectedComponent, (↑B.val : Set V) = c.supp := by
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts B.property
    refine ⟨G.connectedComponentMk a, ?_⟩
    ext b
    rw [mem_coe, ← P.part_eq_of_mem B.property ha, hmem, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact ⟨Reachable.symm, Reachable.symm⟩
  refine ⟨P, fun B ↦ G.comap Subtype.val, fun B ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hsupp B
    change (G.induce (↑B.val : Set V)).Connected
    rw [hc]
    exact c.connected_toSimpleGraph
  · ext a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨B, x, y, hxy, rfl, rfl⟩ := glue_adj.1 h
      exact hxy
    · have ha : a ∈ P.part a := P.mem_part (mem_univ a)
      have hb : b ∈ P.part a := (hmem a b).2 h.reachable
      exact glue_adj.2 ⟨⟨_, P.part_mem.2 (mem_univ a)⟩, ⟨a, ha⟩, ⟨b, hb⟩, h, rfl, rfl⟩

open scoped Classical in
/-- **A graph is a partition of its vertices with a connected graph on each part.** -/
theorem sum_eq_sum_finpartition (F : SimpleGraph V → R) :
    ∑ G, F G = ∑ P : Finpartition (univ : Finset V),
      ∑ K ∈ Fintype.piFinset fun B : P.parts ↦
        ({K : SimpleGraph B.val | K.Connected} : Finset _), F glue[P, K] := by
  rw [sum_sigma']
  refine (sum_bij (fun x _ ↦ glue[x.1, x.2]) (fun _ _ ↦ mem_univ _) ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨P, K⟩ hK ⟨Q, L⟩ hL (h : glue[P, K] = glue[Q, L])
    simp only [mem_sigma, mem_univ, Fintype.mem_piFinset, mem_filter, true_and] at hK hL
    obtain rfl : P = Q := by
      refine finpartition_eq_of_connected (H := glue[P, K]) (fun a b ↦ part_eq_of_glue_adj')
        (fun B hB ↦ ?_) (fun a b hab ↦ part_eq_of_glue_adj' (h ▸ hab)) fun B hB ↦ ?_
      · change (glue[P, K].comap (Subtype.val : B → V)).Connected
        rw [comap_val_glue ⟨B, hB⟩]
        exact hK _
      · rw [h]
        change (glue[Q, L].comap (Subtype.val : B → V)).Connected
        rw [comap_val_glue ⟨B, hB⟩]
        exact hL _
    obtain rfl : K = L := funext fun B ↦ by rw [← comap_val_glue (K := K) B, h, comap_val_glue]
    rfl
  · intro G _
    obtain ⟨P, K, hK, h⟩ := exists_glue_eq' G
    exact ⟨⟨P, K⟩, by simpa using hK, h⟩

/-- The edge product of a graph glued from graphs on the parts is the product over the parts. -/
private lemma finprod_edgeSet_glue (g : Sym2 V → R) :
    ∏ᶠ e ∈ glue[P, K].edgeSet, g e =
      ∏ B : P.parts, ∏ᶠ e ∈ (K B).edgeSet, g (e.map Subtype.val) := by
  have hunion : glue[P, K].edgeSet = ⋃ B : P.parts, Sym2.map Subtype.val '' (K B).edgeSet := by
    rw [edgeSet_iSup]
    exact Set.iUnion_congr fun B ↦ edgeSet_map (.subtype _) (K B)
  have hdisj : Pairwise (Function.onFun Disjoint
      fun B : P.parts ↦ Sym2.map Subtype.val '' (K B).edgeSet) := by
    refine fun B C hne ↦ Set.disjoint_left.2 ?_
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, h⟩
    induction e with
    | mk a b =>
      have ha : a.val ∈ e'.map Subtype.val := by
        rw [h]
        exact Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left _ _, rfl⟩
      obtain ⟨c, -, hc⟩ := Sym2.mem_map.1 ha
      exact hne (Subtype.ext
        (P.disjoint.elim_finset B.property C.property a.val a.property (hc ▸ c.property)))
  rw [hunion, finprod_mem_iUnion hdisj fun _ ↦ Set.toFinite _, finprod_eq_prod_of_fintype]
  exact prod_congr rfl fun B _ ↦
    finprod_mem_image (Sym2.map.injective Subtype.val_injective).injOn

end Partition

section Gas

variable {Λ V : Type*} [Fintype Λ] [Fintype V] [DecidableEq V]

/-- **The sum over all graphs of the edge products** is the product of `1 + g` over all pairs. -/
theorem sum_prod_edgeSet_eq_prod_one_add [CommSemiring R] [DecidableRel (⊤ : SimpleGraph V).Adj]
    (g : Sym2 V → R) :
    ∑ G : SimpleGraph V, ∏ᶠ e ∈ G.edgeSet, g e = ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (1 + g e) := by
  classical
  rw [prod_one_add]
  refine sum_bij' (fun G _ ↦ G.edgeFinset) (fun t _ ↦ fromEdgeSet ↑t) (fun G _ ↦ ?_)
    (fun _ _ ↦ mem_univ _) (fun G _ ↦ ?_) (fun t ht ↦ ?_) fun G _ ↦ ?_
  · exact mem_powerset.2 (edgeFinset_mono le_top)
  · simp
  · rw [← coe_inj, coe_edgeFinset, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e he
    exact not_isDiag_of_mem_edgeSet _ (mem_edgeFinset.1 (mem_powerset.1 ht he))
  · rw [finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite]
    exact prod_congr (by ext; simp) fun _ _ ↦ rfl

variable [CommRing R] [Algebra ℚ R]

/-- The weight of a graph in the gas with activities `u` and pair weight `f`. -/
local notation "W[" u ", " f ", " G "]" =>
  (∑ x : _ → _, (∏ v, u (x v)) * ∏ᶠ e ∈ SimpleGraph.edgeSet G, f (Sym2.map x e))

omit [Algebra ℚ R] in
private lemma weight_iso {W : Type*} [Fintype W] [DecidableEq W] (u : Λ → R) (f : Sym2 Λ → R)
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : W[u, f, G] = W[u, f, H] := by
  refine Fintype.sum_equiv (φ.toEquiv.arrowCongr (.refl Λ)) _ _ fun x ↦ ?_
  change _ = (∏ w, u (x (φ.symm w))) * ∏ᶠ e ∈ H.edgeSet, f (e.map fun w ↦ x (φ.symm w))
  congr 1
  · exact (Equiv.prod_comp φ.toEquiv.symm fun v ↦ u (x v)).symm
  refine finprod_mem_eq_of_bijOn (Sym2.map φ) ⟨fun e he ↦ (φ.map_mem_edgeSet_iff).2 he,
    (Sym2.map.injective φ.injective).injOn, fun e he ↦ ?_⟩ fun e _ ↦ ?_
  · refine ⟨e.map φ.symm, φ.symm.map_mem_edgeSet_iff.2 he, ?_⟩
    simp [Sym2.map_map]
  · simp [Sym2.map_map]

omit [Algebra ℚ R] in
private lemma weight_glue (u : Λ → R) (f : Sym2 Λ → R) {P : Finpartition (univ : Finset V)}
    (K : ∀ B : P.parts, SimpleGraph B.val) :
    W[u, f, ⨆ B : P.parts, (K B).map (Function.Embedding.subtype _)] =
      ∏ B : P.parts, W[u, f, K B] := by
  classical
  set e := (Equiv.subtypeUnivEquiv (mem_univ (α := V))).symm.trans P.equivSigmaParts with he
  set E : (V → Λ) ≃ (∀ B : P.parts, B.val → Λ) :=
    (e.arrowCongr (.refl Λ)).trans (Equiv.piCurry fun (_ : P.parts) _ ↦ Λ)
  rw [Fintype.prod_sum, ← E.sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_mul_distrib, finprod_edgeSet_glue]
  congr 1
  · rw [← Equiv.prod_comp e.symm fun v ↦ u (x v), Fintype.prod_sigma]
    rfl
  · refine prod_congr rfl fun B _ ↦ finprod_mem_congr rfl fun e _ ↦ ?_
    rw [Sym2.map_map]
    rfl

open scoped Classical in
/-- **The Mayer expansion.** The exponential generating function of the sum of the weights of all
graphs is the exponential of that of the connected graphs. -/
theorem egf_mayer_eq_exp (u : Λ → R) (f : Sym2 Λ → R) :
    egf (fun n ↦ ∑ G : SimpleGraph (Fin n), W[u, f, G]) =
      (PowerSeries.exp R).subst
        (egf fun n ↦ ∑ G : SimpleGraph (Fin n) with G.Connected, W[u, f, G]) := by
  set c : ℕ → R := fun n ↦ ∑ G : SimpleGraph (Fin n) with G.Connected, W[u, f, G] with hc
  have hc0 : c 0 = 0 := sum_eq_zero fun G hG ↦
    ((mem_filter.1 hG).2.nonempty.some.elim0)
  rw [← egf_blockProductSum c hc0, egf_inj]
  funext n
  rw [sum_eq_sum_finpartition, blockProductSum_def]
  refine sum_congr rfl fun P _ ↦ ?_
  simp only [weight_glue]
  rw [← prod_univ_sum (fun B : P.parts ↦ ({K : SimpleGraph B.val | K.Connected} : Finset _))
    fun B K ↦ W[u, f, K], ← prod_coe_sort P.parts fun B ↦ c #B]
  refine prod_congr rfl fun B _ ↦ ?_
  have φ (K : SimpleGraph B.val) : K ≃g B.val.equivFin.simpleGraph K :=
    (Iso.comap B.val.equivFin.symm K).symm
  refine sum_equiv B.val.equivFin.simpleGraph (fun K ↦ ?_) fun K _ ↦ weight_iso u f (φ K)
  simp only [mem_filter, mem_univ, true_and]
  exact (φ K).connected_iff

end Gas

section Subsets

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
/-- The sum over the injective words of length `n` of a function of their set of letters. -/
private lemma sum_embedding_eq_factorial_smul {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : Finset Λ → M) :
    ∑ x : Fin n ↪ Λ, g (univ.map x) = n.factorial • ∑ S ∈ univ.powersetCard n, g S := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun x : Fin n ↪ Λ ↦ univ.map x) (t := univ.powersetCard n)
    fun x _ ↦ mem_powersetCard.2 ⟨subset_univ _, by simp⟩, smul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hS' : #S = n := (mem_powersetCard.1 hS).2
  rw [sum_congr rfl fun x hx ↦ congrArg g (mem_filter.1 hx).2, sum_const]
  congr 1
  have hmem {x : Fin n ↪ Λ} (hx : univ.map x = S) (i : Fin n) : x i ∈ S :=
    hx ▸ mem_map_of_mem x (mem_univ i)
  have e : {x : Fin n ↪ Λ // univ.map x = S} ≃ (Fin n ↪ S) :=
    { toFun := fun x ↦ ⟨fun i ↦ ⟨x.val i, hmem x.property i⟩,
        fun i j h ↦ x.val.injective (congrArg Subtype.val h)⟩
      invFun := fun y ↦ ⟨y.trans (.subtype _), eq_of_subset_of_card_le
        (fun a ha ↦ by
          obtain ⟨i, -, rfl⟩ := mem_map.1 ha
          exact (y i).property) (by simp [hS'])⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, hS', Nat.descFactorial_self]

variable [CommRing R]

/-- **A lattice gas as a sum over words.** If two particles at the same point exclude each other,
the sum over all words of length `n` of the pair product, weighted by a function of the set of
letters, is `n!` times the sum over the sets of `n` points. -/
theorem sum_prod_one_add_eq_factorial_smul (f : Sym2 Λ → R) (hf : ∀ a, f s(a, a) = -1) (n : ℕ)
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (g : Finset Λ → R) :
    ∑ x : Fin n → Λ,
        (∏ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, (1 + f (e.map x))) * g (univ.image x) =
      n.factorial •
        ∑ S ∈ univ.powersetCard n, (∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e)) * g S := by
  rw [← sum_embedding_eq_factorial_smul]
  have h0 (x : Fin n → Λ) (hx : ¬Function.Injective x) :
      ∏ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, (1 + f (e.map x)) = 0 := by
    obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.1 hx
    refine prod_eq_zero (i := s(i, j)) (mem_edgeFinset.2 hij) ?_
    rw [Sym2.map_mk, h, hf, add_neg_cancel]
  refine (sum_of_injOn (fun x : Fin n ↪ Λ ↦ (x : Fin n → Λ))
    (DFunLike.coe_injective.injOn) (fun _ _ ↦ mem_univ _) (fun x _ hx ↦ by
      rw [h0 x fun h ↦ hx ⟨⟨x, h⟩, mem_univ _, rfl⟩, zero_mul]) fun x _ ↦ ?_).symm
  rw [map_eq_image]
  refine congrArg (· * g (univ.image x)) ?_
  rw [← map_eq_image]
  refine (prod_bij (fun e _ ↦ e.map x) (fun e he ↦ ?_) (fun a _ b _ h ↦
    Sym2.map.injective x.injective h) (fun e he ↦ ?_) fun _ _ ↦ rfl).symm
  · induction e with
    | mk i j =>
      simp only [mem_edgeFinset, mem_edgeSet, top_adj] at he
      simp [x.injective.eq_iff, he]
  · induction e with
    | mk a b =>
      simp only [mem_filter, mk_mem_sym2_iff, mem_map, mem_univ, true_and,
        Sym2.mk_isDiag_iff] at he
      obtain ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, hne⟩ := he
      exact ⟨s(i, j), mem_edgeFinset.2 ((top_adj i j).2 fun h ↦ hne (congrArg x h)), rfl⟩

variable [Algebra ℚ R]

open scoped Classical in
/-- The sum over all graphs of the placement sums, weighted by a function of the set of occupied
points, is the weighted partition polynomial. -/
private lemma egf_sum_graphs_eq_sum_sets (f : Sym2 Λ → R) (hf : ∀ a, f s(a, a) = -1)
    (g : Finset Λ → R) :
    egf (fun n ↦ ∑ G : SimpleGraph (Fin n),
        ∑ x : Fin n → Λ, (∏ᶠ e ∈ G.edgeSet, f (e.map x)) * g (univ.image x)) =
      ∑ S : Finset Λ, monomial #S ((∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e)) * g S) := by
  ext n
  rw [coeff_egf, sum_comm]
  simp_rw [← sum_mul, sum_prod_edgeSet_eq_prod_one_add]
  rw [sum_prod_one_add_eq_factorial_smul f hf, nsmul_eq_mul, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel ((Nat.cast_ne_zero (R := ℚ)).2 n.factorial_ne_zero), map_one, one_mul,
    map_sum]
  conv_rhs => rw [← sum_fiberwise_of_maps_to (g := Finset.card (α := Λ))
    (t := range (Fintype.card Λ + 1)) fun S _ ↦ mem_range.2 (Nat.lt_succ_of_le (card_le_univ S))]
  rw [sum_eq_single n]
  · rw [powersetCard_eq_filter, powerset_univ]
    exact sum_congr rfl fun S hS ↦ by rw [(mem_filter.1 hS).2, coeff_monomial_same]
  · exact fun m _ hm ↦ sum_eq_zero fun S hS ↦ by
      rw [coeff_monomial, ite_eq_right]
      exact fun h ↦ hm ((mem_filter.1 hS).2.symm.trans h.symm)
  · refine fun hn ↦ sum_eq_zero fun S hS ↦ (hn (mem_range.2 ?_)).elim
    exact Nat.lt_succ_of_le ((mem_filter.1 hS).2 ▸ card_le_univ S)

/-- A power series solving a linear differential equation with zero initial value vanishes. -/
private lemma eq_zero_of_derivative_eq_mul {D E : R⟦X⟧} (h0 : constantCoeff D = 0)
    (h : d⁄dX D = E * D) : D = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa using h0
    | succ n =>
      have hn := congrArg (coeff n) h
      have hz : coeff n (E * D) = 0 := by
        rw [coeff_mul]
        exact sum_eq_zero fun p hp ↦ by
          rw [ih p.2 (by rw [HasAntidiagonal.mem_antidiagonal] at hp; omega), map_zero, mul_zero]
      have hu : IsUnit ((n : R) + 1) := by
        have := (isUnit_iff_ne_zero.2 (Nat.cast_add_one_ne_zero (R := ℚ) n)).map (algebraMap ℚ R)
        simpa using this
      rw [coeff_derivative, hz, hu.mul_left_eq_zero] at hn
      simpa using hn

/-- The first-order part of a series over the dual numbers. -/
local notation "δ[" P "]" => PowerSeries.mk fun n ↦ TrivSqZeroExt.snd (coeff n P)

omit [Algebra ℚ R] in
private lemma snd_series_mul (a b : (TrivSqZeroExt R R)⟦X⟧) :
    δ[a * b] = PowerSeries.map (TrivSqZeroExt.fstHom R R R).toRingHom a * δ[b] +
      δ[a] * PowerSeries.map (TrivSqZeroExt.fstHom R R R).toRingHom b := by
  ext n
  simp only [coeff_mk, coeff_mul, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, map_add,
    coeff_map, ← sum_add_distrib, smul_eq_mul, op_smul_eq_mul]
  rfl

omit [Algebra ℚ R] in
private lemma snd_series_derivative (a : (TrivSqZeroExt R R)⟦X⟧) : δ[d⁄dX a] = d⁄dX δ[a] := by
  ext n
  simp [coeff_derivative, TrivSqZeroExt.snd_mul, mul_comm]

/-- Over the dual numbers, the first-order part of an exponential is that of the exponent times the
exponential. -/
private lemma snd_eq_mul_of_eq_exp_subst {Z C : (TrivSqZeroExt R R)⟦X⟧}
    (hC : constantCoeff C = 0) (hZ : Z = (PowerSeries.exp (TrivSqZeroExt R R)).subst C) :
    δ[Z] = δ[C] * PowerSeries.map (TrivSqZeroExt.fstHom R R R).toRingHom Z := by
  set φ : TrivSqZeroExt R R →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
  have hs := HasSubst.of_constantCoeff_zero' hC
  have hder : d⁄dX Z = Z * d⁄dX C := by rw [hZ, derivative_subst hs, derivative_exp]
  have hfst : d⁄dX (PowerSeries.map φ Z) =
      PowerSeries.map φ Z * d⁄dX (PowerSeries.map φ C) := by
    have hm (P : (TrivSqZeroExt R R)⟦X⟧) :
        d⁄dX (PowerSeries.map φ P) = PowerSeries.map φ (d⁄dX P) := by
      ext n; simp [coeff_derivative]
    rw [hm, hm, hder, map_mul]
  have hsnd : d⁄dX δ[Z] = PowerSeries.map φ Z * d⁄dX δ[C] + δ[Z] * d⁄dX (PowerSeries.map φ C) := by
    rw [← snd_series_derivative, ← snd_series_derivative, hder, snd_series_mul]
    congr 2
    ext n; simp [coeff_derivative, φ]
  refine sub_eq_zero.1 (eq_zero_of_derivative_eq_mul (E := d⁄dX (PowerSeries.map φ C)) ?_ ?_)
  · have hZ0 : TrivSqZeroExt.snd (constantCoeff Z) = 0 := by
      rw [hZ, ← coeff_zero_eq_constantCoeff_apply, coeff_subst' hs, finsum_eq_single _ 0]
      · simp
      · intro d hd
        simp [coeff_zero_eq_constantCoeff_apply, hC, zero_pow hd]
    have h0 (P : (TrivSqZeroExt R R)⟦X⟧) :
        constantCoeff δ[P] = TrivSqZeroExt.snd (constantCoeff P) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    rw [map_sub, map_mul, h0, h0, hZ0, hC, TrivSqZeroExt.snd_zero, zero_mul, sub_zero]
  · rw [map_sub, Derivation.leibniz, hsnd, hfst]
    simp only [smul_eq_mul]
    ring

omit [Algebra ℚ R] [Fintype Λ] [DecidableEq Λ] in
/-- The weight of a placed graph with dual-number marks: its value and its marked value. -/
private lemma weight_dual (f : Sym2 Λ → R) (m : Λ → R) {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → Λ) :
    (∏ v, (1 + TrivSqZeroExt.inr (m (x v)) : TrivSqZeroExt R R)) *
        ∏ᶠ e ∈ G.edgeSet, (TrivSqZeroExt.inl (f (e.map x)) : TrivSqZeroExt R R) =
      TrivSqZeroExt.inl (∏ᶠ e ∈ G.edgeSet, f (e.map x)) +
        TrivSqZeroExt.inr ((∏ᶠ e ∈ G.edgeSet, f (e.map x)) * ∑ i, m (x i)) := by
  have hprod (s : Finset (Fin n)) :
      ∏ v ∈ s, (1 + TrivSqZeroExt.inr (m (x v)) : TrivSqZeroExt R R) =
        1 + TrivSqZeroExt.inr (∑ v ∈ s, m (x v)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, TrivSqZeroExt.inr_add]
      simp only [mul_add, add_mul, one_mul, mul_one, TrivSqZeroExt.inr_mul_inr, add_zero]
      abel
  have hmap : ∏ᶠ e ∈ G.edgeSet, (TrivSqZeroExt.inl (f (e.map x)) : TrivSqZeroExt R R) =
      TrivSqZeroExt.inl (∏ᶠ e ∈ G.edgeSet, f (e.map x)) := by
    have hfin := Set.toFinite G.edgeSet
    rw [finprod_mem_eq_finite_toFinset_prod _ hfin, finprod_mem_eq_finite_toFinset_prod _ hfin]
    exact (map_prod (TrivSqZeroExt.inlHom R R) _ _).symm
  rw [hprod, hmap, add_mul, one_mul, TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul, mul_comm]

omit [DecidableEq Λ] in
private lemma map_fst_egf_marked (f : Sym2 Λ → R) (m : Λ → R)
    (c : ∀ n, SimpleGraph (Fin n) → Prop) [∀ n, DecidablePred (c n)] :
    PowerSeries.map (TrivSqZeroExt.fstHom R R R).toRingHom
        (egf fun n ↦ ∑ G with c n G, ∑ x : Fin n → Λ,
          (∏ v, (1 + TrivSqZeroExt.inr (m (x v)) : TrivSqZeroExt R R)) *
            ∏ᶠ e ∈ G.edgeSet, (TrivSqZeroExt.inl (f (e.map x)) : TrivSqZeroExt R R)) =
      egf fun n ↦ ∑ G with c n G, ∑ x : Fin n → Λ, ∏ᶠ e ∈ G.edgeSet, f (e.map x) := by
  ext n
  rw [coeff_map, coeff_egf, coeff_egf, map_mul, RingHom.map_rat_algebraMap, map_sum]
  exact congrArg _ (sum_congr rfl fun G _ ↦ by simp [weight_dual, map_sum])

omit [DecidableEq Λ] in
private lemma snd_egf_marked (f : Sym2 Λ → R) (m : Λ → R)
    (c : ∀ n, SimpleGraph (Fin n) → Prop) [∀ n, DecidablePred (c n)] :
    δ[egf fun n ↦ ∑ G with c n G, ∑ x : Fin n → Λ,
        (∏ v, (1 + TrivSqZeroExt.inr (m (x v)) : TrivSqZeroExt R R)) *
          ∏ᶠ e ∈ G.edgeSet, (TrivSqZeroExt.inl (f (e.map x)) : TrivSqZeroExt R R)] =
      egf fun n ↦ ∑ G with c n G, ∑ x : Fin n → Λ,
        (∏ᶠ e ∈ G.edgeSet, f (e.map x)) * ∑ i, m (x i) := by
  ext n
  have hq (q : ℚ) : algebraMap ℚ (TrivSqZeroExt R R) q =
      TrivSqZeroExt.inl (algebraMap ℚ R q) :=
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (TrivSqZeroExt R R))
      ((TrivSqZeroExt.inlHom R R).comp (algebraMap ℚ R))) q
  rw [coeff_mk, coeff_egf, coeff_egf, hq, TrivSqZeroExt.inl_mul_eq_smul,
    TrivSqZeroExt.snd_smul, smul_eq_mul, TrivSqZeroExt.snd_sum]
  exact congrArg _ (sum_congr rfl fun G _ ↦ by simp [weight_dual, TrivSqZeroExt.snd_sum])

open scoped Classical in
/-- **The marked cluster expansion of a lattice gas.** The partition polynomial, weighted by the
sum of a mark over the occupied points, is the series of the marked connected sums times the
partition polynomial. -/
theorem sum_marked_gas_eq (f : Sym2 Λ → R) (hf : ∀ a, f s(a, a) = -1) (m : Λ → R) :
    ∑ S : Finset Λ, monomial #S ((∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e)) * ∑ v ∈ S, m v) =
      egf (fun n ↦ ∑ G : SimpleGraph (Fin n) with G.Connected,
          ∑ x : Fin n → Λ, (∏ᶠ e ∈ G.edgeSet, f (e.map x)) * ∑ i, m (x i)) *
        ∑ S : Finset Λ, monomial #S (∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e)) := by
  set u : Λ → TrivSqZeroExt R R := fun v ↦ 1 + TrivSqZeroExt.inr (m v) with hu
  set f' : Sym2 Λ → TrivSqZeroExt R R := fun e ↦ TrivSqZeroExt.inl (f e) with hf'
  have hfst (c : ∀ n, SimpleGraph (Fin n) → Prop) [∀ n, DecidablePred (c n)] :=
    map_fst_egf_marked f m c
  have hsnd (c : ∀ n, SimpleGraph (Fin n) → Prop) [∀ n, DecidablePred (c n)] :=
    snd_egf_marked f m c
  have hexp := egf_mayer_eq_exp u f'
  have hC : constantCoeff (egf fun n ↦ ∑ G : SimpleGraph (Fin n) with G.Connected,
      ∑ x : Fin n → Λ, (∏ v, u (x v)) * ∏ᶠ e ∈ G.edgeSet, f' (e.map x)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, sum_eq_zero (fun G hG ↦
      (mem_filter.1 hG).2.nonempty.some.elim0), mul_zero]
  have key := snd_eq_mul_of_eq_exp_subst hC hexp
  have h1 := hsnd (fun _ _ ↦ True)
  have h0 := hfst (fun _ _ ↦ True)
  simp only [filter_true] at h1 h0
  rw [h1, h0, hsnd fun _ G ↦ G.Connected] at key
  have hZ := egf_sum_graphs_eq_sum_sets f hf (fun _ ↦ 1)
  simp only [mul_one] at hZ
  rw [← hZ, ← key, ← egf_sum_graphs_eq_sum_sets f hf fun S ↦ ∑ v ∈ S, m v]
  congr 1
  funext n
  refine sum_comm.trans ((sum_congr rfl fun x _ ↦ ?_).trans sum_comm)
  by_cases hx : Function.Injective x
  · rw [sum_image hx.injOn]
  · have h0' : ∑ G : SimpleGraph (Fin n), ∏ᶠ e ∈ G.edgeSet, f (e.map x) = 0 := by
      obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.1 hx
      classical
      rw [sum_prod_edgeSet_eq_prod_one_add]
      refine prod_eq_zero (i := s(i, j)) (mem_edgeFinset.2 hij) ?_
      rw [Sym2.map_mk, h, hf, add_neg_cancel]
    rw [← sum_mul, ← sum_mul, h0', zero_mul, zero_mul]

open scoped Classical in
/-- **The cluster expansion of a lattice gas.** The logarithmic derivative `X Z' / Z` of the
partition polynomial is the series of `n` times the connected sums. -/
theorem X_mul_derivative_gas (f : Sym2 Λ → R) (hf : ∀ a, f s(a, a) = -1) :
    X * d⁄dX (∑ S : Finset Λ, monomial #S (∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e))) =
      egf (fun n ↦ (n : R) * ∑ G : SimpleGraph (Fin n) with G.Connected,
          ∑ x : Fin n → Λ, ∏ᶠ e ∈ G.edgeSet, f (e.map x)) *
        ∑ S : Finset Λ, monomial #S (∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e)) := by
  have h := sum_marked_gas_eq f hf fun _ ↦ (1 : R)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← sum_mul] at h
  conv_rhs => enter [1, 1, n]; rw [mul_comm]
  rw [← h, map_sum, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, coeff_monomial]
    split_ifs with h0
    · rw [← h0, Nat.cast_zero, mul_zero]
    · rfl
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_monomial, coeff_monomial]
    split_ifs with hn
    · rw [← hn]; push_cast; ring
    · rw [zero_mul]

end Subsets

end SimpleGraph
