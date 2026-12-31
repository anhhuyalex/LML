/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantCoupling
import LeanMachineLearning.ForMathlib.InformationTheory.HammingSingle

/-!
# Tree sums on a sublattice

Let the sites `V'` and bonds `E'` embed into `V` and `E`, such that every bond of `E` between two
sites of `V'` is a bond of `E'`. The sum over the all odd spanning trees of a configuration on `V'`
is then, after renaming the bond variables, that of its extension by zero to `V`.

## Main results

* `Matrix.sum_trees_extend`: the tree sum of an extension by zero.
* `Matrix.exists_embeddings_of_positions`: a region given by positions embeds into a larger one.
* `Matrix.aeval_sum_sq_trees_of_embedding`: the sum of the squares of the tree sums over the
  configurations supported on the sublattice, computed on the sublattice.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, proof of Proposition A.1, where the residues of
  the four boxes are compared on the large one.
-/

public section

open Finset MvPolynomial
open scoped Matrix.TreeSum

namespace Matrix

/-- **A region embeds into a larger one**: let sites carry positions in an additive group, and let
a bond in direction `d` go from its source to the position shifted by `δ d`, with every such pair
joined. If each position of the smaller region occurs in the larger one, then its sites and bonds
embed, and every bond of the larger region between two of its sites is one of its bonds. -/
theorem exists_embeddings_of_positions {V V' E E' P D : Type*} [Add P] {δ : D → P}
    {pos : V → P} {pos' : V' → P}
    (hpos' : Function.Injective pos') {a b : E → V} {dir : E → D}
    (hb : ∀ e, pos (b e) = pos (a e) + δ (dir e))
    (hinj : Function.Injective fun e ↦ (a e, dir e))
    (hbonds : ∀ u v d, pos v = pos u + δ d → ∃ e, a e = u ∧ b e = v ∧ dir e = d)
    {a' b' : E' → V'} {dir' : E' → D} (hb' : ∀ e, pos' (b' e) = pos' (a' e) + δ (dir' e))
    (hinj' : Function.Injective fun e ↦ (a' e, dir' e))
    (hbonds' : ∀ u v d, pos' v = pos' u + δ d → ∃ e, a' e = u ∧ b' e = v ∧ dir' e = d)
    (hsub : ∀ u, ∃ v, pos v = pos' u) :
    ∃ (ιV : V' ↪ V) (ιE : E' ↪ E), (∀ u, pos (ιV u) = pos' u) ∧ (∀ e, a (ιE e) = ιV (a' e)) ∧
      (∀ e, b (ιE e) = ιV (b' e)) ∧ (∀ e, dir (ιE e) = dir' e) ∧
      ∀ e, a e ∈ Set.range ιV → b e ∈ Set.range ιV → e ∈ Set.range ιE := by
  choose ιV hιV using hsub
  choose ιE hιa hιb hιd using fun e : E' ↦
    hbonds (ιV (a' e)) (ιV (b' e)) (dir' e) (by rw [hιV, hιV, hb'])
  have hVinj : Function.Injective ιV := fun u v h ↦ hpos' (by rw [← hιV u, ← hιV v, h])
  have hEinj : Function.Injective ιE := fun e f h ↦ by
    refine hinj' (Prod.ext (hVinj ?_) ?_)
    · rw [← hιa, ← hιa, h]
    · change dir' e = dir' f
      rw [← hιd e, ← hιd f, h]
  refine ⟨⟨ιV, hVinj⟩, ⟨ιE, hEinj⟩, hιV, hιa, hιb, hιd, fun e ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  change ιV u = a e at hu
  change ιV v = b e at hv
  obtain ⟨f, hfa, -, hfd⟩ := hbonds' u v (dir e) (by rw [← hιV, ← hιV, hu, hv, hb])
  refine ⟨f, hinj (Prod.ext ?_ ?_)⟩
  · change a (ιE f) = a e
    rw [hιa, hfa, hu]
  · change dir (ιE f) = dir e
    rw [hιd, hfd]

variable {V V' E E' α : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

omit [Fintype V] [Fintype V'] in
/-- Extending by zero a sum of indicators of two points. -/
private lemma sum_single_add_single_comp (ιV : V' ↪ V) (p q : α → V') (s : Finset α) :
    ∑ x ∈ s, (Pi.single (ιV (p x)) 1 + Pi.single (ιV (q x)) 1 : V → ZMod 2) =
      Function.extend ιV (∑ x ∈ s, (Pi.single (p x) 1 + Pi.single (q x) 1 : V' → ZMod 2)) 0 := by
  have h (v : V') : (Pi.single (ιV v) 1 : V → ZMod 2) = Function.extend ιV (Pi.single v 1) 0 :=
    (ιV.injective.extend_single v 1).symm
  have hL := map_sum (Function.ExtendByZero.linearMap (ZMod 2) (ZMod 2) ιV)
    (fun x ↦ (Pi.single (p x) 1 + Pi.single (q x) 1 : V' → ZMod 2)) s
  simp only [map_add] at hL
  simp only [h]
  exact hL.symm

variable (a b : E → V) (a' b' : E' → V') (ιV : V' ↪ V) (ιE : E' ↪ E)

omit [Fintype V] [Fintype V'] in
/-- A set of bonds of the sublattice is an all odd spanning tree of the extension by zero exactly
when it is one of the configuration. -/
private lemma isTree_map_iff (ha : ∀ e, a (ιE e) = ιV (a' e)) (hb : ∀ e, b (ιE e) = ιV (b' e))
    (t : V' → ZMod 2) (F : Finset E') :
    𝒜[a, b, Function.extend ιV t 0, F.map ιE] ↔ 𝒜[a', b', t, F] := by
  classical
  have hsum : ∑ e ∈ F.map ιE, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) =
      Function.extend ιV (∑ e ∈ F, (Pi.single (a' e) 1 + Pi.single (b' e) 1 : V' → ZMod 2)) 0 := by
    rw [sum_map, ← sum_single_add_single_comp ιV]
    exact sum_congr rfl fun e _ ↦ by rw [ha, hb]
  have himage (c : E → V) (c' : E' → V') (hc : ∀ e, c (ιE e) = ιV (c' e)) :
      (F.map ιE).image c = (F.image c').map ιV := by
    rw [map_eq_image, map_eq_image, image_image, image_image]
    exact image_congr fun e _ ↦ hc e
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [hsum]
    exact ⟨fun h ↦ funext fun v ↦ by
      simpa only [ιV.injective.extend_apply] using congrFun h (ιV v), fun h ↦ by rw [h]⟩
  · simp only [forall_mem_map, ha, hb, ιV.injective.extend_apply]
  · simp only [forall_mem_map, ha, hb]
    constructor
    · intro h W hW
      simpa only [mem_map' ιV] using h (W.map ιV) (by simpa only [mem_map' ιV] using hW)
    · intro h W hW
      simpa only [mem_preimage] using h (W.preimage ιV ιV.injective.injOn)
        (by simpa only [mem_preimage] using hW)
  · rw [himage a a' ha, himage b b' hb, ← map_union, card_map, card_map]

variable [Fintype E] [Fintype E'] [DecidableEq E] [DecidableEq E'] {k : Type*} [Field k]

/-- **The tree sum of an extension by zero**: if every bond between two sites of the sublattice is a
bond of the sublattice, the tree sum of the extension by zero is the tree sum on the sublattice with
renamed bond variables. -/
theorem sum_trees_extend (ha : ∀ e, a (ιE e) = ιV (a' e)) (hb : ∀ e, b (ιE e) = ιV (b' e))
    (hfull : ∀ e, a e ∈ Set.range ιV → b e ∈ Set.range ιV → e ∈ Set.range ιE) (ζ : k)
    (t : V' → ZMod 2) :
    𝒫[a, b, ζ, Function.extend ιV t 0] = rename ιE 𝒫[a', b', ζ, t] := by
  classical
  rw [map_sum]
  symm
  refine sum_bij (fun F _ ↦ F.map ιE) (fun F hF ↦ ?_) (fun F _ G _ h ↦ Finset.map_injective ιE h)
    (fun G hG ↦ ?_) fun F _ ↦ ?_
  · exact mem_filter.2 ⟨mem_univ _,
      (isTree_map_iff a b a' b' ιV ιE ha hb t F).2 (mem_filter.1 hF).2⟩
  · have hsupp (v : V) (hv : Function.extend ιV t 0 v ≠ 0) : v ∈ Set.range ιV :=
      by_contra fun h ↦ hv (Function.extend_apply' _ _ _ h)
    have hsub : G ⊆ (univ : Finset E').map ιE := fun e he ↦ by
      have h := (mem_filter.1 hG).2.2.1 e he
      obtain ⟨e', rfl⟩ := hfull e (hsupp _ h.1) (hsupp _ h.2)
      exact mem_map_of_mem _ (mem_univ _)
    obtain ⟨F, -, rfl⟩ := subset_map_iff.1 hsub
    exact ⟨F, mem_filter.2 ⟨mem_univ _,
      (isTree_map_iff a b a' b' ιV ιE ha hb t F).1 (mem_filter.1 hG).2⟩, rfl⟩
  rw [map_mul, rename_C, map_prod, prod_map]
  simp only [rename_X]
  congr 2
  let f : F ↪ F.map ιE := ⟨fun x ↦ ⟨ιE x.val, mem_map_of_mem _ x.property⟩,
    fun x y h ↦ Subtype.ext (ιE.injective (congrArg Subtype.val h))⟩
  have hf : (univ : Finset F).map f = univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_map.1 y.property
    exact mem_map.2 ⟨⟨x, hx⟩, mem_univ _, Subtype.ext hxy⟩
  rw [← hf, weakOrderSum_map_of_isEmpty f Empty.elim Empty.elim]
  refine weakOrderSum_congr _ _ _ _ fun D _ _ _ ↦ ?_
  have h : ∑ e ∈ D.map f, (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2) =
      Function.extend ιV
        (∑ e ∈ D, (Pi.single (a' e.val) 1 + Pi.single (b' e.val) 1 : V' → ZMod 2)) 0 := by
    rw [sum_map, ← sum_single_add_single_comp ιV]
    exact sum_congr rfl fun e _ ↦ by rw [← ha, ← hb]; rfl
  simp only [Function.comp_apply, h, hammingNorm_extend_zero ιV.injective]

/-- The sum of the squares of the tree sums over the configurations supported on the sublattice is
computed on the sublattice. -/
theorem aeval_sum_sq_trees_of_embedding (ha : ∀ e, a (ιE e) = ιV (a' e))
    (hb : ∀ e, b (ιE e) = ιV (b' e))
    (hfull : ∀ e, a e ∈ Set.range ιV → b e ∈ Set.range ιV → e ∈ Set.range ιE) (ζ : k) {ι : Type*}
    (dir : E → ι) (n : ℕ) :
    aeval (fun e ↦ (X (dir e) : MvPolynomial ι k))
        (∑ u : V → ZMod 2 with hammingNorm u = n ∧ ∀ v ∉ Set.range ιV, u v = 0,
          𝒫[a, b, ζ, u] ^ 2) =
      aeval (fun e ↦ (X (dir (ιE e)) : MvPolynomial ι k))
        (∑ t : V' → ZMod 2 with hammingNorm t = n, 𝒫[a', b', ζ, t] ^ 2) := by
  classical
  have hres (u : V → ZMod 2) (hu : ∀ v ∉ Set.range ιV, u v = 0) :
      Function.extend ιV (u ∘ ιV) 0 = u := by
    ext v
    by_cases h : ∃ w, ιV w = v
    · obtain ⟨w, rfl⟩ := h
      exact ιV.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, hu v h]
  have hsum : ∑ u : V → ZMod 2 with hammingNorm u = n ∧ ∀ v ∉ Set.range ιV, u v = 0,
      𝒫[a, b, ζ, u] ^ 2 = rename ιE (∑ t : V' → ZMod 2 with hammingNorm t = n,
        𝒫[a', b', ζ, t] ^ 2) := by
    rw [map_sum]
    symm
    refine sum_bij (fun t _ ↦ Function.extend ιV t 0) (fun t ht ↦ ?_) (fun t _ t' _ h ↦ ?_)
      (fun u hu ↦ ?_) fun t _ ↦ ?_
    · refine mem_filter.2 ⟨mem_univ _, ?_, fun v hv ↦ Function.extend_apply' _ _ _ hv⟩
      rw [hammingNorm_extend_zero ιV.injective]
      exact (mem_filter.1 ht).2
    · funext v
      simpa only [ιV.injective.extend_apply] using congrFun h (ιV v)
    · obtain ⟨-, hn, h0⟩ := mem_filter.1 hu
      refine ⟨u ∘ ιV, mem_filter.2 ⟨mem_univ _, ?_⟩, hres u h0⟩
      rwa [← hammingNorm_extend_zero ιV.injective, hres u h0]
    · rw [sum_trees_extend a b a' b' ιV ιE ha hb hfull, map_pow]
  rw [hsum, aeval_rename]
  rfl

end Matrix
