/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionTreeNormalForm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantDegree
public import LeanMachineLearning.ForMathlib.RingTheory.PrimitiveRootPow
public import LeanMachineLearning.ForMathlib.Combinatorics.BondSetAmplitude
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingFirstResidue
public import TauCeti.FieldTheory.RatFunc.Specialization

/-!
# The couplings of the vacuum at the first resonance are spanning trees

In the resonant normal form for the charge `hammingNorm s` modulo `m + 1`, take a configuration `t`
with `m + 1` flipped spins. Its couplings with the empty configuration start in degree `m`, and a
monomial of degree at most `m` in them is squarefree, its bonds touch exactly the sites of `t`, each
with odd degree, and they form one bond less than sites: a spanning tree of `t` with all degrees
odd.

## Main results

* `Matrix.exists_eigenvalue_first_residue_sum_trees`: the first residue of the vacuum eigenvalue
  over the rational functions is a sum of squares of tree sums.
* `Matrix.coeff_aeval_sum_sq_trees_ne_zero`: the first residue stays nonzero when the bonds of each
  direction share one variable.
* `Matrix.coupling_sub_sum_trees_mem`: at a primitive root of unity, the coupling is the sum over
  the all odd spanning trees.
* `Matrix.tree_of_coeff_coupling_ne_zero`
* `Matrix.coeff_coupling_eq_weakOrderSum`: over a field, at a primitive root of unity, the
  coefficient of such a tree is its sum over weak orders.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemmas A.4 and A.5. The argument through the
  generator, which agrees with the normal form in this degree, is from no source.
-/

public section

open Finset Matrix MvPolynomial IsNilpotent

namespace Matrix

local notation "𝕄[" δ ", " w "]" =>
  Matrix.of fun s s' ↦ ∑ b : Finset _ with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, w e

local notation "Sq[" σ ", " k "]" =>
  MvPolynomial σ k ⧸ Ideal.span (Set.range fun e : σ ↦ (X e : MvPolynomial σ k) ^ 2)

variable {R A V E : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℚ A] [Fintype V]
  [DecidableEq V] [Fintype E]

/-- A coupling of the vacuum with a configuration of `m + 1` flipped spins agrees with the
generator, up to the weight of the row, modulo degree `m + 1`. -/
private lemma coupling_sub_generator_mem {N m : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hT : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    {t : V → ZMod 2} (ht : hammingNorm t = m + 1) {s s' : V → ZMod 2}
    (hss : s = 0 ∧ s' = t ∨ s = t ∧ s' = 0) :
    T s s' - π (C ((p ^ hammingNorm s : Rˣ) : R)) *
        (log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) * T) :
          Matrix (V → ZMod 2) (V → ZMod 2) A) s s' ∈
      (idealOfVars E R).map π ^ (m + 1) := by
  set J := (idealOfVars E R).map π with hJ
  set d : (V → ZMod 2) → Aˣ := fun s ↦ Units.map (π.comp C).toMonoidHom (p ^ hammingNorm s)
    with hd
  change T s s' - (d s : A) * log (diagonal (fun s ↦ (((d s)⁻¹ : Aˣ) : A)) * T) s s' ∈ J ^ (m + 1)
  set U := diagonal (fun s ↦ (((d s)⁻¹ : Aˣ) : A)) * T with hU
  have hI : J ^ (N + 1) = ⊥ := by
    rw [hJ, ← Ideal.map_pow, ← hker]
    exact (Ideal.map_eq_bot_iff_le_ker π).2 le_rfl
  have hU1 (x y) : (U - 1) x y ∈ J := by
    rw [hU, hT]
    exact diagonal_inv_mul_exp_conj_sub_one_mem (d := d) hI
      (convolution_sub_one_mem _ _ fun e ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)) hS
      x y
  have hUn : IsNilpotent (U - 1) := isNilpotent_of_forall_mem hI hU1
  set W := log U with hW
  have hWmem (x y) : W x y ∈ J := log_apply_mem hUn hU1 x y
  have hWblock (x y : V → ZMod 2) (h : (hammingNorm x : ZMod (m + 1)) ≠ hammingNorm y) :
      W x y = 0 := by
    refine log_apply_eq_zero_of_block (fun s ↦ (hammingNorm s : ZMod (m + 1))) (fun x y h ↦ ?_) h
    have hxy : x ≠ y := by rintro rfl; exact h rfl
    rw [hU, diagonal_mul, hC x y h, mul_zero]
  have hTW : T = diagonal (fun s ↦ (d s : A)) * exp W := by
    rw [hW, exp_log hUn, hU, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    simp
  have hsmall (u : V → ZMod 2) (hu : u ≠ 0) : W 0 u ∈ J ^ m ∧ W u 0 ∈ J ^ m := by
    by_cases hres : (hammingNorm u : ZMod (m + 1)) = 0
    · have hle : m ≤ m * (hammingNorm u / (m + 1)) :=
        Nat.le_mul_of_pos_right m (Nat.div_pos (Nat.le_of_dvd (hammingNorm_pos_iff.2 hu)
          ((ZMod.natCast_eq_zero_iff _ _).1 hres)) m.succ_pos)
      have hres0 : (hammingNorm u : ZMod (m + 1)) = hammingNorm (0 : V → ZMod 2) := by
        simpa using hres
      subst hT
      have h₁ := generator_apply_mem_pow_of_resonant π hπ hker a b hp₁ hS h0 hC hres0
      have h₂ := generator_apply_mem_pow_of_resonant π hπ hker a b hp₁ hS h0 hC hres0.symm
      simp only [hammingNorm_zero, Nat.cast_zero, zero_sub, sub_zero, Int.natAbs_neg,
        Int.natAbs_natCast] at h₁ h₂
      exact ⟨Ideal.pow_le_pow_right hle h₂, Ideal.pow_le_pow_right hle h₁⟩
    · rw [hWblock 0 u (by simpa using Ne.symm hres), hWblock u 0 (by simpa using hres)]
      exact ⟨zero_mem _, zero_mem _⟩
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have key := exp_apply_sub_apply_mem_pow (J := J) (m := m) (W := W)
    (isNilpotent_of_forall_mem hI hWmem) hWmem (fun u hu ↦ (hsmall u hu).1)
    (fun u hu ↦ (hsmall u hu).2) ht0
  have h : T s s' - (d s : A) * W s s' = d s * (exp W s s' - W s s') := by
    rw [hTW, diagonal_mul, mul_sub]
  rw [h]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hss
  exacts [key.1, key.2]

/-- **The couplings at the first resonance are all odd spanning trees** (Li, Li, Qi and Sun, used in
Lemma A.5): a monomial of degree at most `m` of a coupling of the vacuum with a configuration `t` of
`m + 1` flipped spins is squarefree, has degree `m`, its bonds form a connected set, they touch
exactly the sites where their number is odd, which are those of `t`, and there is one site more than
there are bonds. -/
theorem tree_of_coeff_coupling_ne_zero {N m : ℕ} (hmN : m ≤ N) (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hT : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    {t : V → ZMod 2} (ht : hammingNorm t = m + 1) {s s' : V → ZMod 2}
    (hss : s = 0 ∧ s' = t ∨ s = t ∧ s' = 0) {f : MvPolynomial E R} (hf : π f = T s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ m) (hcoeff : f.coeff ν ≠ 0) :
    ν.degree = m ∧ (∀ e ∈ ν.support, ν e = 1) ∧
      (∀ W : Finset V, (∀ e ∈ ν.support, a e ∈ W ↔ b e ∈ W) →
        (∀ e ∈ ν.support, a e ∈ W) ∨ ∀ e ∈ ν.support, a e ∉ W) ∧
      Finsupp.weight (fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) ν = t ∧
      (univ.filter fun v ↦ t v ≠ 0) = ν.support.image a ∪ ν.support.image b ∧
      #(ν.support.image a ∪ ν.support.image b) = #ν.support + 1 := by
  have hdiff := coupling_sub_generator_mem π hπ hker a b hp₁ hT hS h0 hC ht hss
  set W : Matrix (V → ZMod 2) (V → ZMod 2) A :=
    log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) * T) with hW
  obtain ⟨g, hg⟩ := hπ (W s s')
  set c : R := ((p ^ hammingNorm s : Rˣ) : R) with hc
  -- the two lifts agree through degree `m`
  have hsub : f - C c * g ∈ idealOfVars E R ^ (m + 1) := by
    have h : π (f - C c * g) ∈ (idealOfVars E R ^ (m + 1)).map π := by
      rwa [map_sub, map_mul, hf, hg, Ideal.map_pow]
    have h' := Ideal.mem_comap.2 h
    rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, hker,
      sup_eq_left.2 (Ideal.pow_le_pow_right (by omega))] at h'
    exact h'
  have hcg : g.coeff ν ≠ 0 := fun h ↦ by
    refine hcoeff ?_
    have h' : (f - C c * g).coeff ν = 0 := by
      by_contra hne
      have := (mem_pow_idealOfVars_iff _ _).1 hsub ν (mem_support_iff.2 hne)
      omega
    simpa [coeff_C_mul, h] using h'
  rw [hW, hT] at hg
  have hgen := weight_eq_and_unsplittable_of_coeff_generator_ne_zero π hπ hker a b hp₁ hS h0
    (fun x y h ↦ hT ▸ hC x y h) hg
    (hν.trans hmN) hcg
  have hw : Finsupp.weight
      (fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) ν = t := by
    rw [hgen.1]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hss
    · rw [sub_zero]
    · rw [zero_sub]
      exact funext fun v ↦ ZMod.neg_eq_self_mod_two _
  have hle := Finsupp.hammingNorm_weight_boundary_le_degree_add_one a b ν hgen.2
  rw [hw, ht] at hle
  have htree := Finsupp.eq_one_of_hammingNorm_weight_boundary_eq a b ν hgen.2
    (by rw [hw, ht]; omega)
  rw [hw] at htree
  exact ⟨by omega, htree.1, hgen.2, hw, htree.2⟩

omit [Algebra ℚ R] in
/-- A polynomial whose monomials all contain a square has no squarefree coefficient. -/
private lemma coeff_eq_zero_of_mem_span_sq {σ : Type*} {p : MvPolynomial σ R}
    (hp : p ∈ Ideal.span (Set.range fun e : σ ↦ (X e : MvPolynomial σ R) ^ 2)) {ν : σ →₀ ℕ}
    (hν : ∀ e, ν e ≤ 1) : p.coeff ν = 0 := by
  have h : (Set.range fun e : σ ↦ (X e : MvPolynomial σ R) ^ 2) =
      (fun s ↦ monomial s (1 : R)) '' Set.range fun e : σ ↦ Finsupp.single e 2 := by
    rw [← Set.range_comp]
    exact congrArg _ (funext fun e ↦ X_pow_eq_monomial)
  rw [h] at hp
  by_contra hne
  obtain ⟨_, ⟨e, rfl⟩, hle⟩ := mem_ideal_span_monomial_image.1 hp ν (mem_support_iff.2 hne)
  have := (hle e).trans (hν e)
  rw [Finsupp.single_eq_same] at this
  omega

omit [Fintype E] in
/-- Distinct boundaries of the subsets of `F` are the same as an injective boundary on the bonds
of `F`. -/
private lemma injective_sum_subtype {M : Type*} [AddCommMonoid M] {δ : E → M} {F : Finset E}
    (hinj : Set.InjOn (fun B : Finset E ↦ ∑ e ∈ B, δ e) F.powerset) :
    Function.Injective fun D : Finset F ↦ ∑ e ∈ D, δ e.val := fun D D' h ↦ by
  have hmem (D : Finset F) : D.map (Function.Embedding.subtype (· ∈ F)) ∈ F.powerset :=
    mem_powerset.2 (map_subtype_subset D)
  refine Finset.map_injective (Function.Embedding.subtype (· ∈ F)) (hinj (hmem D) (hmem D') ?_)
  simpa only [sum_map, Function.Embedding.subtype_apply] using h

omit [Fintype E] in
/-- A proper nonempty set of bonds of `F` has a number of flipped spins which does not vanish
modulo `m + 1`, when the subsets of `F` have distinct boundaries ending in the support of
`t = ∂F`. -/
private lemma hammingNorm_boundary_cast_ne_zero {m : ℕ} (a b : E → V) {F : Finset E}
    (hinj : Set.InjOn (fun B : Finset E ↦ ∑ e ∈ B,
      (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) F.powerset) {t : V → ZMod 2}
    (hFt : ∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = t)
    (ht : hammingNorm t = m + 1) (htouch : ∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0)
    {D : Finset F} (h0 : D.Nonempty) (hD : D ≠ univ) :
    (hammingNorm (∑ e ∈ D, (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) :
      ZMod (m + 1)) ≠ 0 := by
  classical
  set δ := fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) with hδ
  set B := D.map (Function.Embedding.subtype (· ∈ F)) with hBdef
  have hB : B ⊆ F := map_subtype_subset D
  have hBF : B ≠ F := fun h ↦ hD <| Finset.map_injective (Function.Embedding.subtype (· ∈ F)) <|
    h.trans (by rw [univ_eq_attach, attach_map_val])
  set u := ∑ e ∈ B, δ e with hu
  rw [show ∑ e ∈ D, δ e.val = u by rw [hu, hBdef, sum_map]; rfl]
  have hsub : (univ.filter fun v ↦ u v ≠ 0) ⊆ univ.filter fun v ↦ t v ≠ 0 := fun v hv ↦ by
    refine mem_filter.2 ⟨mem_univ v, fun htv ↦ (mem_filter.1 hv).2 ?_⟩
    rw [hu, Finset.sum_apply]
    refine sum_eq_zero fun e he ↦ ?_
    have h1 : v ≠ a e := fun h ↦ (htouch e (hB he)).1 (h ▸ htv)
    have h2 : v ≠ b e := fun h ↦ (htouch e (hB he)).2 (h ▸ htv)
    simp [hδ, h1, h2]
  have hu0 : u ≠ 0 := fun h ↦ (h0.map (f := Function.Embedding.subtype (· ∈ F))).ne_empty <|
    hinj (mem_powerset.2 hB) (mem_powerset.2 (empty_subset F)) (by simpa using h)
  have hlt : hammingNorm u < m + 1 := by
    refine lt_of_le_of_ne (ht ▸ card_le_card hsub) fun h ↦ hBF <|
      hinj (mem_powerset.2 hB) (mem_powerset.2 Subset.rfl) ?_
    have heq := eq_of_subset_of_card_le hsub (show hammingNorm t ≤ hammingNorm u by omega)
    change u = ∑ e ∈ F, δ e
    rw [hFt]
    funext v
    have hiff : u v ≠ 0 ↔ t v ≠ 0 := by simpa using Finset.ext_iff.1 heq v
    exact (show ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y by decide) _ _ hiff
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd (hammingNorm_pos_iff.2 hu0) h) (by omega)

omit [Fintype E] in
/-- Keeping only the bonds of `F`, with square-zero couplings, factors through the truncation at
any degree at least the number of bonds of `F`. -/
private lemma exists_ringHom_restrict_bonds [DecidableEq E] {k B : Type*} [CommRing k]
    [CommRing B] {N : ℕ} (π : MvPolynomial E k →+* B) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E k ^ (N + 1)) {F : Finset E} (hFN : #F ≤ N) :
    ∃ ψ : B →+* Sq[F, k],
      (∀ q, ψ (π q) = Ideal.Quotient.mk _ (killCompl (Subtype.val_injective (p := (· ∈ F))) q)) ∧
      (∀ e : E, ψ (π (X e)) = if h : e ∈ F then Ideal.Quotient.mk _ (X ⟨e, h⟩) else 0) ∧
      (∀ r, ψ (π (C r)) = algebraMap k _ r) ∧
      (idealOfVars E k).map π ≤
        (Ideal.span (Set.range fun e : F ↦ Ideal.Quotient.mk _ (X e))).comap ψ := by
  set κ := killCompl (R := k) (Subtype.val_injective (p := (· ∈ F))) with hκ
  have hκX (e : E) : κ (X e) = if h : e ∈ F then X ⟨e, h⟩ else 0 := by
    split_ifs with h
    · rw [← rename_X (R := k) Subtype.val ⟨e, h⟩]
      exact AlgHom.congr_fun (killCompl_comp_rename _) _
    · rw [hκ, killCompl, aeval_X, dite_eq_right (by simpa using h)]
  have hsq : RingHom.ker π ≤ RingHom.ker ((Ideal.Quotient.mk
      (Ideal.span (Set.range fun e : F ↦ (X e : MvPolynomial F k) ^ 2))).comp κ.toRingHom) := by
    refine hker.le.trans fun q hq ↦ Ideal.Quotient.eq_zero_iff_mem.2 ?_
    refine idealOfVars_pow_le_span_sq (Ideal.pow_le_pow_right (I := idealOfVars F k)
      (show Fintype.card F + 1 ≤ N + 1 by simpa using hFN) ?_)
    have h : (idealOfVars E k).map κ.toRingHom ≤ idealOfVars F k := by
      refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
      rintro _ ⟨e, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hκX]
      split_ifs
      exacts [Ideal.subset_span ⟨_, rfl⟩, zero_mem _]
    refine Ideal.pow_right_mono h _ ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hq
  set ψ := π.liftOfSurjective hπ ⟨_, hsq⟩ with hψ
  have hψπ (q : MvPolynomial E k) : ψ (π q) = Ideal.Quotient.mk _ (κ q) :=
    π.liftOfRightInverse_comp_apply _ _ _ q
  have hψX (e : E) : ψ (π (X e)) =
      if h : e ∈ F then Ideal.Quotient.mk _ (X ⟨e, h⟩) else 0 := by
    rw [hψπ, hκX]
    split_ifs <;> simp
  refine ⟨ψ, hψπ, hψX, fun r ↦ by rw [hψπ, hκ, killCompl_C]; rfl, ?_⟩
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ ⟨e, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, hψX]
  split_ifs
  exacts [Ideal.subset_span ⟨_, rfl⟩, zero_mem _]

omit [Fintype E] in
/-- A polynomial which, with only the bonds of `F` and square-zero couplings, is `w` times their
product, has coefficient `w` at the product of the bonds of `F`. -/
private lemma coeff_eq_of_mk_killCompl {k : Type*} [CommRing k] {F : Finset E}
    {f : MvPolynomial E k} {w : k}
    (h : (Ideal.Quotient.mk _ (killCompl (Subtype.val_injective (p := (· ∈ F))) f) : Sq[F, k]) =
      algebraMap k _ w * ∏ e : F, Ideal.Quotient.mk _ (X e)) :
    f.coeff (∑ e ∈ F, Finsupp.single e 1) = w := by
  classical
  rw [← map_prod, IsScalarTower.algebraMap_apply k (MvPolynomial F k),
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq, algebraMap_eq] at h
  set ν : F →₀ ℕ := ∑ e : F, Finsupp.single e 1 with hν
  have hν1 (e : F) : ν e ≤ 1 := by
    rw [hν, sum_apply, sum_eq_single e (fun c _ hc ↦ Finsupp.single_eq_of_ne' hc)
      (fun h ↦ absurd (mem_univ e) h), Finsupp.single_eq_same]
  have h0 := coeff_eq_zero_of_mem_span_sq h hν1
  have hprod : ∏ e : F, (X e : MvPolynomial F k) = monomial ν 1 := by
    rw [hν, monomial_sum_one]
    rfl
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C_mul, hprod, coeff_monomial,
    ite_eq_left rfl, mul_one, sub_eq_zero, coeff_killCompl] at h0
  have hmd : ν.mapDomain Subtype.val = ∑ e ∈ F, Finsupp.single e 1 := by
    rw [hν, Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single]
    exact sum_coe_sort F fun e ↦ Finsupp.single e 1
  rwa [hmd] at h0

omit [DecidableEq V] in
/-- The convolution matrix of the bonds, with couplings vanishing outside `F`, is that of the bonds
of `F`. -/
private lemma convolution_map_restrict {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (δ : E → V → ZMod 2) (w : E → A) {F : Finset E}
    (hw : ∀ e ∉ F, ψ (w e) = 0) :
    (𝕄[δ, w]).map ψ = 𝕄[fun e : F ↦ δ e.val, fun e : F ↦ ψ (w e.val)] := by
  classical
  ext1 s s'
  simp only [map_apply, of_apply, map_sum, map_prod]
  exact Finset.sum_filter_prod_eq_of_injective (f := (Subtype.val : F → E))
    Subtype.val_injective δ _ (fun e he ↦ hw e (by simpa using he)) _

/-- **The coefficient of a tree** (Li, Li, Qi and Sun, Lemmas A.4 and A.5): over a field, with the
weight a primitive root of unity of order `m + 1`, the coefficient of the bonds of `F` in the
coupling from the empty state to `t = ∂F`, with `m + 1` flipped spins, is the sum of `F` over weak
orders, when the subsets of `F` have distinct boundaries and end in the sites of `t`. -/
theorem coeff_coupling_eq_weakOrderSum [DecidableEq E] {k B : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra ℚ B] {N m : ℕ} (π : MvPolynomial E k →+* B) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E k ^ (N + 1)) (a b : E → V) {ζ : k}
    (hζ : IsPrimitiveRoot ζ (m + 1)) {S T : Matrix (V → ZMod 2) (V → ZMod 2) B}
    (hT : T = exp S * (diagonal (fun s ↦ π (C (ζ ^ hammingNorm s))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E k).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    {F : Finset E} (hFN : #F ≤ N) (hF : F.Nonempty)
    (hinj : Set.InjOn (fun B : Finset E ↦ ∑ e ∈ B,
      (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) F.powerset) {t : V → ZMod 2}
    (hFt : ∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = t)
    (ht : hammingNorm t = m + 1) (htouch : ∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0)
    {f : MvPolynomial E k} (hf : π f = T t 0) :
    f.coeff (∑ e ∈ F, Finsupp.single e 1) =
      weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
        (fun D : Finset F ↦ ζ ^ hammingNorm (∑ e ∈ D,
            (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) *
          Ring.inverse (1 - ζ ^ hammingNorm (∑ e ∈ D,
            (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)))) univ := by
  set δ := fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) with hδ
  set x : F → Sq[F, k] := fun e ↦ Ideal.Quotient.mk _ (X e) with hx
  obtain ⟨ψ, hψπ, hψX, hψC, hψJ⟩ := exists_ringHom_restrict_bonds π hπ hker hFN
  -- the normal form of the bonds of `F` alone
  have : Nonempty F := hF.to_subtype
  have huniv : ∑ e : F, δ e.val = t := by rw [← hFt, ← sum_coe_sort F]
  set d : (V → ZMod 2) → kˣ := fun s ↦ Units.mk0 ζ (hζ.ne_zero m.succ_ne_zero) ^ hammingNorm s
    with hd
  have hdval (s) : (d s : k) = ζ ^ hammingNorm s := by rw [hd]; simp
  have hgap (s s' : V → ZMod 2) (h : (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s') :
      IsUnit ((d s' : k) - d s) := by
    rw [hdval, hdval]
    exact hζ.isUnit_pow_sub_pow m.succ_ne_zero h.symm
  have hd1 : d (∑ e : F, δ e.val) = 1 :=
    Units.ext (by rw [hdval, huniv, ht, hζ.pow_eq_one, Units.val_one])
  obtain ⟨S', -, hS', h0', hC', hX⟩ := Matrix.exists_exp_conj_apply_eq_weakOrderSum (R := k)
    (fun e : F ↦ δ e.val) (fun e ↦ funext fun v ↦ CharTwo.add_self_eq_zero (δ e.val v))
    (injective_sum_subtype hinj) (fun s ↦ (hammingNorm s : ZMod (m + 1))) d hgap (by simp [hd]) hd1
    fun D hD hD' ↦ by
      rw [hammingNorm_zero, Nat.cast_zero]
      exact hammingNorm_boundary_cast_ne_zero a b hinj hFt ht htouch hD hD'
  rw [huniv] at hX
  -- it is the image of the normal form, by uniqueness
  have hI : (idealOfVars E k).map π ^ (N + 1) = ⊥ := by
    rw [← Ideal.map_pow, ← hker]
    exact (Ideal.map_eq_bot_iff_le_ker π).2 le_rfl
  have hJ : Ideal.span (Set.range x) ^ (Fintype.card F + 1) = ⊥ := by
    have h : Ideal.span (Set.range x) = (idealOfVars F k).map (Ideal.Quotient.mk _) := by
      rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
      rfl
    rw [h, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact idealOfVars_pow_le_span_sq
  have hD : ((diagonal fun s ↦ π (C (ζ ^ hammingNorm s))) * 𝕄[δ, fun e ↦ π (X e)]).map ψ =
      diagonal (fun s ↦ algebraMap k _ (d s : k)) * 𝕄[fun e : F ↦ δ e.val, x] := by
    rw [Matrix.map_mul, diagonal_map (map_zero ψ), convolution_map_restrict ψ δ _
      fun e he ↦ by rw [hψX, dite_eq_right he]]
    simp [hψC, hψX, hdval, hx]
  have heq : S.map ψ = S' := map_conjugator_eq ψ hI hJ hψJ
    (fun s ↦ (hammingNorm s : ZMod (m + 1)))
    (fun s ↦ Units.map (algebraMap k Sq[F, k]).toMonoidHom (d s))
    (fun s s' h ↦ by simpa using (hgap s s' h).map (algebraMap k Sq[F, k]))
    (convolution_sub_one_mem _ _ fun e ↦ Ideal.subset_span ⟨e, rfl⟩) hT hD hS h0 hC hS' h0' hC'
  have hTψ : T.map ψ = exp S' * (diagonal (fun s ↦ algebraMap k _ (d s : k)) *
      𝕄[fun e : F ↦ δ e.val, x]) * exp (-S') := by
    rw [hT, map_exp_conj (isNilpotent_of_forall_mem hI hS), hD, heq]
  exact (coeff_eq_of_mk_killCompl ((hψπ f).symm.trans
    (by
      rw [hf]
      exact (congrArg (fun M : Matrix (V → ZMod 2) (V → ZMod 2) _ ↦ M t 0) hTψ).trans hX))).trans
    (by simp only [hdval, hδ])

/-- A polynomial whose coefficient at the product of the variables of `F ∈ 𝒯` is `W F`, and whose
coefficient at `ν` vanishes unless `ν` is such a product, agrees at `ν` with `∑ W F ∏ X e`. -/
private lemma coeff_sub_sum_prod_X_eq_zero {σ R : Type*} [CommRing R] (𝒯 : Finset (Finset σ))
    (W : Finset σ → R) {f : MvPolynomial σ R}
    (hcoeff : ∀ F ∈ 𝒯, f.coeff (∑ e ∈ F, Finsupp.single e 1) = W F) {ν : σ →₀ ℕ}
    (htree : f.coeff ν ≠ 0 → ∃ F ∈ 𝒯, ∑ e ∈ F, Finsupp.single e 1 = ν) :
    (f - ∑ F ∈ 𝒯, C (W F) * ∏ e ∈ F, X e).coeff ν = 0 := by
  classical
  have hsupp (F : Finset σ) : (∑ e ∈ F, Finsupp.single e 1).support = F := by
    ext e
    simp [sum_apply, Finsupp.single_apply]
  have hmono (F : Finset σ) : ∏ e ∈ F, (X e : MvPolynomial σ R) =
      monomial (∑ e ∈ F, Finsupp.single e 1) 1 := by
    rw [monomial_sum_one]
    rfl
  have hsum : (∑ F ∈ 𝒯, C (W F) * ∏ e ∈ F, X e).coeff ν =
      ∑ F ∈ 𝒯, if ∑ e ∈ F, Finsupp.single e 1 = ν then W F else 0 := by
    rw [AddMonoidAlgebra.coeff_sum, sum_apply]
    refine sum_congr rfl fun F _ ↦ ?_
    rw [coeff_C_mul, hmono, coeff_monomial, mul_ite, mul_one, mul_zero]
    exact if_congr eq_comm rfl rfl
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, hsum, sub_eq_zero]
  by_cases h : ∃ F ∈ 𝒯, ∑ e ∈ F, Finsupp.single e 1 = ν
  · obtain ⟨F, hF, rfl⟩ := h
    rw [sum_eq_single F (fun G _ hG ↦ ite_eq_right fun h ↦ hG ?_) (fun h ↦ absurd hF h),
      ite_eq_left rfl, hcoeff F hF]
    rw [← hsupp G, h, hsupp]
  · rw [sum_eq_zero fun F hF ↦ ite_eq_right fun hFν ↦ h ⟨F, hF, hFν⟩]
    by_contra hne
    exact h (htree hne)

/-- A monomial of degree at most `m` of the coupling at a primitive root of unity is the product of
the bonds of an all odd spanning tree of `t`. -/
private lemma exists_tree_of_coeff_coupling_ne_zero [DecidableEq E] {k B : Type*} [Field k]
    [CharZero k] [CommRing B] [Algebra ℚ B] {N m : ℕ} (hmN : m ≤ N) (π : MvPolynomial E k →+* B)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E k ^ (N + 1))
    (a b : E → V) {ζ : k} (hζ : IsPrimitiveRoot ζ (m + 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) B}
    (hT : T = exp S * (diagonal (fun s ↦ π (C (ζ ^ hammingNorm s))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E k).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    {t : V → ZMod 2} (ht : hammingNorm t = m + 1) {f : MvPolynomial E k} (hf : π f = T t 0)
    {ν : E →₀ ℕ} (hν : ν.degree ≤ m) (hcoeff : f.coeff ν ≠ 0) :
    ∃ F ∈ univ.filter (fun F : Finset E ↦
        (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t ∧
          (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) ∧
          (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
            (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) ∧
          #(F.image a ∪ F.image b) = #F + 1),
      ∑ e ∈ F, Finsupp.single e 1 = ν := by
  set p : kˣ := Units.mk0 ζ (hζ.ne_zero m.succ_ne_zero) with hp
  have hp' : IsPrimitiveRoot p (m + 1) := IsPrimitiveRoot.coe_units_iff.1 hζ
  have hp₁ (j : ℤ) (hj : ¬((m + 1 : ℕ) : ℤ) ∣ j) : IsUnit (((p ^ j : kˣ) : k) - 1) :=
    isUnit_iff_ne_zero.2 <| sub_ne_zero.2 fun h ↦
      hj ((hp'.zpow_eq_one_iff_dvd j).1 (Units.ext h))
  have hT' : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : kˣ) : k))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) := by
    simpa only [hp, Units.val_pow_eq_pow_val, Units.val_mk0] using hT
  obtain ⟨-, h1, hsplit, hw, himage, hcard⟩ := tree_of_coeff_coupling_ne_zero hmN π hπ hker a b
    hp₁ hT' hS h0 hC ht (Or.inr ⟨rfl, rfl⟩) hf hν hcoeff
  have hind : ∑ e ∈ ν.support, Finsupp.single e 1 = ν := by
    conv_rhs => rw [← ν.sum_single]
    exact sum_congr rfl fun e he ↦ by rw [h1 e he]
  have hmem (v : V) (hv : v ∈ ν.support.image a ∪ ν.support.image b) : t v ≠ 0 := by
    rw [← himage] at hv
    exact (mem_filter.1 hv).2
  have htouch (e : E) (he : e ∈ ν.support) : t (a e) ≠ 0 ∧ t (b e) ≠ 0 :=
    ⟨hmem _ (mem_union_left _ (mem_image_of_mem a he)),
      hmem _ (mem_union_right _ (mem_image_of_mem b he))⟩
  refine ⟨ν.support, mem_filter.2 ⟨mem_univ _, ?_, htouch, hsplit, hcard⟩, hind⟩
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  exact sum_congr rfl fun e he ↦ by rw [h1 e he, one_smul]

/-- **The coupling at the first resonance is the sum of the all odd spanning trees** (Li, Li, Qi
and Sun, Lemma A.5): over a field, at a primitive root of unity of order `m + 1`, the coupling from
the empty state to `t`, with `m + 1` flipped spins, is, modulo degree `m + 1`, the sum over the
spanning trees `F` of `t` with all degrees odd of their tree amplitudes. -/
theorem coupling_sub_sum_trees_mem [DecidableEq E] {k B : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra ℚ B] {N m : ℕ} (hmN : m ≤ N) (π : MvPolynomial E k →+* B)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E k ^ (N + 1))
    (a b : E → V) {ζ : k} (hζ : IsPrimitiveRoot ζ (m + 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) B}
    (hT : T = exp S * (diagonal (fun s ↦ π (C (ζ ^ hammingNorm s))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E k).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    {t : V → ZMod 2} (ht : hammingNorm t = m + 1) {f : MvPolynomial E k} (hf : π f = T t 0) :
    f - ∑ F : Finset E with
        (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t ∧
          (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) ∧
          (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
            (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) ∧
          #(F.image a ∪ F.image b) = #F + 1,
      C (weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
        (fun D : Finset F ↦ ζ ^ hammingNorm (∑ e ∈ D,
            (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) *
          Ring.inverse (1 - ζ ^ hammingNorm (∑ e ∈ D,
            (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)))) univ) *
        ∏ e ∈ F, X e ∈ idealOfVars E k ^ (m + 1) := by
  classical
  set 𝒯 := univ.filter fun F : Finset E ↦
    (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t ∧
      (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) ∧
      (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
        (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) ∧
      #(F.image a ∪ F.image b) = #F + 1 with h𝒯
  set W : Finset E → k := fun F ↦ weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
    (fun D : Finset F ↦ ζ ^ hammingNorm (∑ e ∈ D,
        (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) *
      Ring.inverse (1 - ζ ^ hammingNorm (∑ e ∈ D,
        (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)))) univ with hW
  change f - ∑ F ∈ 𝒯, C (W F) * ∏ e ∈ F, X e ∈ _
  have hcoeff (F : Finset E) (hF : F ∈ 𝒯) : f.coeff (∑ e ∈ F, Finsupp.single e 1) = W F := by
    obtain ⟨-, hFt, htouch, hsplit, hcard⟩ := mem_filter.1 hF
    have hle : #(F.image a ∪ F.image b) ≤ m + 1 := by
      refine ht ▸ card_le_card (union_subset ?_ ?_) <;>
        refine image_subset_iff.2 fun e he ↦ mem_filter.2 ⟨mem_univ _, ?_⟩
      exacts [(htouch e he).1, (htouch e he).2]
    have hne : F.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by simp [h] at hcard
    exact coeff_coupling_eq_weakOrderSum π hπ hker a b hζ hT hS h0 hC (by omega) hne
      (Finsupp.injOn_sum_boundary_powerset a b F hsplit hcard) hFt ht htouch hf
  have htree (ν : E →₀ ℕ) (hν : ν.degree ≤ m) (h : f.coeff ν ≠ 0) :
      ∃ F ∈ 𝒯, ∑ e ∈ F, Finsupp.single e 1 = ν :=
    exists_tree_of_coeff_coupling_ne_zero hmN π hπ hker a b hζ hT hS h0 hC ht hf hν h
  refine (mem_pow_idealOfVars_iff _ _).2 fun ν hν ↦ ?_
  by_contra hlt
  refine mem_support_iff.1 hν ?_
  exact coeff_sub_sum_prod_X_eq_zero 𝒯 W hcoeff (htree ν (by omega))

-- The sum over the all odd spanning trees of `t` of their tree amplitudes.
local macro "𝒫[" a:term ", " b:term ", " ζ:term ", " t:term "]" : term => `(
  ∑ F : Finset _ with
    (∑ e ∈ F, (Pi.single ($a e) 1 + Pi.single ($b e) 1 : _ → ZMod 2)) = $t ∧
      (∀ e ∈ F, $t ($a e) ≠ 0 ∧ $t ($b e) ≠ 0) ∧
      (∀ W : Finset _, (∀ e ∈ F, $a e ∈ W ↔ $b e ∈ W) →
        (∀ e ∈ F, $a e ∈ W) ∨ ∀ e ∈ F, $a e ∉ W) ∧
      #(F.image $a ∪ F.image $b) = #F + 1,
    C (weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
      (fun D : Finset F ↦ $ζ ^ hammingNorm (∑ e ∈ D,
          (Pi.single ($a e.val) 1 + Pi.single ($b e.val) 1 : _ → ZMod 2)) *
        Ring.inverse (1 - $ζ ^ hammingNorm (∑ e ∈ D,
          (Pi.single ($a e.val) 1 + Pi.single ($b e.val) 1 : _ → ZMod 2)))) univ) * ∏ e ∈ F, X e)

omit [Fintype E] in
/-- A set of bonds with boundary `t`, all of whose ends lie in the support of `t`, touches exactly
the sites of `t`. -/
private lemma image_union_image_eq_support (a b : E → V) {F : Finset E}
    {t : V → ZMod 2} (hFt : ∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = t)
    (htouch : ∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) :
    F.image a ∪ F.image b = univ.filter fun v ↦ t v ≠ 0 := by
  classical
  refine Subset.antisymm (union_subset ?_ ?_) fun v hv ↦ ?_
  · exact image_subset_iff.2 fun e he ↦ mem_filter.2 ⟨mem_univ _, (htouch e he).1⟩
  · exact image_subset_iff.2 fun e he ↦ mem_filter.2 ⟨mem_univ _, (htouch e he).2⟩
  by_contra h
  refine (mem_filter.1 hv).2 ?_
  rw [← hFt, Finset.sum_apply]
  refine sum_eq_zero fun e he ↦ ?_
  rw [mem_union, not_or] at h
  have h1 : v ≠ a e := fun hv ↦ h.1 (hv ▸ mem_image_of_mem a he)
  have h2 : v ≠ b e := fun hv ↦ h.2 (hv ▸ mem_image_of_mem b he)
  simp [h1, h2]

/-- Every all odd spanning tree of `t`, with `m + 1` flipped spins, has `m` bonds. -/
private lemma sum_trees_mem_pow [DecidableEq E] {k : Type*} [Field k] (a b : E → V) {m : ℕ}
    (ζ : k) {t : V → ZMod 2} (ht : hammingNorm t = m + 1) :
    𝒫[a, b, ζ, t] ∈ idealOfVars E k ^ m := by
  refine sum_mem fun F hF ↦ Ideal.mul_mem_left _ _ ?_
  obtain ⟨-, hFt, htouch, -, hcard⟩ := mem_filter.1 hF
  have hF : #F = m := by
    have : #(F.image a ∪ F.image b) = m + 1 := by
      rw [image_union_image_eq_support a b hFt htouch]
      exact ht
    omega
  rw [← hF, ← prod_const]
  exact Ideal.prod_mem_prod fun e _ ↦ Ideal.subset_span ⟨e, rfl⟩

/-- The square of a series is unchanged modulo degree `2 * m + 1` by a change in degree `m + 1`
of a series of degree `m`. -/
private lemma sq_sub_sq_mem_pow {A : Type*} [CommRing A] {I : Ideal A} {m : ℕ} {h P : A}
    (hP : P ∈ I ^ m) (he : h - P ∈ I ^ (m + 1)) : h ^ 2 - P ^ 2 ∈ I ^ (2 * m + 1) := by
  have hh : h ∈ I ^ m := by
    simpa using add_mem (Ideal.pow_le_pow_right m.le_succ he) hP
  have := Ideal.mul_mem_mul he (add_mem hh hP)
  rw [← pow_add] at this
  convert this using 2 <;> ring

/-- At a root of unity of order `m + 1`, the couplings of the normal form over `k` between the
vacuum and the configurations of `m + 1` flipped spins have, in total, the product of the tree
sum with itself. -/
private lemma sum_coupling_mul_eq_sum_sq [DecidableEq E] {k B : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra ℚ B] {m : ℕ} (π : MvPolynomial E k →+* B) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E k ^ (2 * m + 1)) (a b : E → V) {ζ : k}
    (hζ : IsPrimitiveRoot ζ (m + 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) B}
    (hT : T = exp S * (diagonal (fun s ↦ π (C (ζ ^ hammingNorm s))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
        fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E k).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0) :
    ∑ t : V → ZMod 2 with hammingNorm t = m + 1, T 0 t * T t 0 =
      π (∑ t : V → ZMod 2 with hammingNorm t = m + 1, 𝒫[a, b, ζ, t] ^ 2) := by
  have hnil : (idealOfVars E k).map π ^ (2 * m + 1) = ⊥ := by
    rw [← Ideal.map_pow, ← hker]
    exact (Ideal.map_eq_bot_iff_le_ker π).2 le_rfl
  set d : (V → ZMod 2) → Bˣ := fun s ↦
    Units.map (π.comp C).toMonoidHom (Units.mk0 ζ (hζ.ne_zero m.succ_ne_zero) ^ hammingNorm s)
    with hd
  have hdval (s) : (d s : B) = π (C (ζ ^ hammingNorm s)) := by simp [hd]
  rw [map_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  replace ht := (mem_filter.1 ht).2
  set M : Matrix (V → ZMod 2) (V → ZMod 2) B :=
    𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)] with hM
  have hsymm : T 0 t = T t 0 := by
    have hMs : Mᵀ = M := by
      ext s s'
      have hs : s - s' = s' - s := funext fun v ↦ by
        rw [Pi.sub_apply, Pi.sub_apply, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
      simp only [hM, transpose_apply, of_apply, hs]
    have hM1 : ∀ i j, (M - 1) i j ∈ (idealOfVars E k).map π :=
      convolution_sub_one_mem _ _ fun e ↦ Ideal.mem_map_of_mem π (Ideal.subset_span ⟨e, rfl⟩)
    have hD : (diagonal fun s ↦ (d s : B)) = diagonal fun s ↦ π (C (ζ ^ hammingNorm s)) := by
      simp only [hdval]
    have hd' : ∀ s s' : V → ZMod 2, (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' →
        IsUnit ((d s' : B) - d s) := fun s s' h ↦ by
      rw [hdval, hdval, ← map_sub, ← map_sub]
      exact (hζ.isUnit_pow_sub_pow m.succ_ne_zero h.symm).map (π.comp C)
    have hT' : exp S * ((diagonal fun s ↦ (d s : B)) * M) * exp (-S) = T := by rw [hD, hT]
    have h := weight_mul_normalForm_symm hnil (fun s : V → ZMod 2 ↦
      (hammingNorm s : ZMod (m + 1))) d hd' hMs hM1 hS h0 (fun i j hij ↦ by
        rw [hT']
        exact hC i j hij) 0 t
    rw [hT', hdval, hdval, hammingNorm_zero, pow_zero, ht, hζ.pow_eq_one, map_one, map_one,
      one_mul, mul_one] at h
    exact h.symm
  obtain ⟨f, hf⟩ := hπ (T t 0)
  have htrees := coupling_sub_sum_trees_mem (show m ≤ 2 * m by omega) π hπ hker a b hζ hT hS h0
    hC ht hf
  have hmem : f ^ 2 - 𝒫[a, b, ζ, t] ^ 2 ∈ idealOfVars E k ^ (2 * m + 1) :=
    sq_sub_sq_mem_pow (sum_trees_mem_pow a b ζ ht) htrees
  rw [hsymm, ← hf, ← sq, ← map_pow, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hker]
  exact hmem

/-- Evaluating a normal form over a ring `R` at a root of unity gives, between the vacuum and the
configurations of `m + 1` flipped spins, couplings whose products add up to the squares of the tree
sums. -/
private lemma sum_map_coupling_eq_sum_sq [DecidableEq E] {R k : Type*} [CommRing R] [Algebra ℚ R]
    [Field k] [CharZero k] {m : ℕ} (a b : E → V) {ζ : k}
    (hζ : IsPrimitiveRoot ζ (m + 1)) (g : R →+* k) {p : Rˣ} (hgp : g p = ζ)
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) (MvPolynomial E R ⧸ idealOfVars E R ^ (2 * m + 1))}
    (hT : T = exp S * (diagonal (fun s ↦ Ideal.Quotient.mk _ (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
        fun e ↦ Ideal.Quotient.mk _ (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map (Ideal.Quotient.mk _))
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0) :
    ∑ t : V → ZMod 2 with hammingNorm t = m + 1,
        Ideal.quotientMap _ (MvPolynomial.map g)
          (MvPolynomial.idealOfVars_pow_le_comap_map g _) (T 0 t * T t 0) =
      Ideal.Quotient.mk (idealOfVars E k ^ (2 * m + 1))
        (∑ t : V → ZMod 2 with hammingNorm t = m + 1, 𝒫[a, b, ζ, t] ^ 2) := by
  set G := Ideal.quotientMap _ (MvPolynomial.map g)
    (MvPolynomial.idealOfVars_pow_le_comap_map (σ := E) g (2 * m + 1)) with hG
  have hGC (r : R) : G (Ideal.Quotient.mk _ (C r)) = Ideal.Quotient.mk _ (C (g r)) := by
    simp [hG, Ideal.quotientMap_mk]
  have hGX (e : E) : G (Ideal.Quotient.mk _ (X e)) = Ideal.Quotient.mk _ (X e) := by
    simp [hG, Ideal.quotientMap_mk]
  have hnil : (idealOfVars E R).map (Ideal.Quotient.mk (idealOfVars E R ^ (2 * m + 1))) ^
      (2 * m + 1) = ⊥ := by
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  have hTG : T.map G = exp (S.map G) * (diagonal (fun s ↦ Ideal.Quotient.mk _
      (C (ζ ^ hammingNorm s))) * 𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
        fun e ↦ Ideal.Quotient.mk _ (X e)]) * exp (-S.map G) := by
    have hD : (diagonal fun s : V → ZMod 2 ↦
        (Ideal.Quotient.mk (idealOfVars E R ^ (2 * m + 1)))
          (C ((p ^ hammingNorm s : Rˣ) : R))).map G =
        diagonal fun s ↦ Ideal.Quotient.mk _ (C (ζ ^ hammingNorm s)) := by
      rw [diagonal_map (map_zero G)]
      refine congrArg diagonal (funext fun s ↦ ?_)
      rw [hGC, Units.val_pow_eq_pow_val, map_pow, hgp]
    rw [hT, map_exp_conj (isNilpotent_of_forall_mem hnil hS), Matrix.map_mul, hD]
    congr 3
    ext1 s s'
    simp [map_sum, map_prod, hGX]
  have hJ : ((idealOfVars E R).map (Ideal.Quotient.mk _)).map G ≤
      (idealOfVars E k).map (Ideal.Quotient.mk (idealOfVars E k ^ (2 * m + 1))) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, hGX]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)
  simp only [map_mul]
  exact sum_coupling_mul_eq_sum_sq _ Ideal.Quotient.mk_surjective Ideal.mk_ker a b hζ
    (S := S.map G) (T := T.map G) hTG (fun s s' ↦ hJ (Ideal.mem_map_of_mem G (hS s s')))
    (fun s s' h ↦ by rw [map_apply, h0 s s' h, map_zero])
    fun s s' h ↦ by rw [map_apply, hC s s' h, map_zero]

/-- **The first residue at a root of unity is a sum of squares of tree sums** (Li, Li, Qi and Sun,
Lemma A.5, equation (A.7)): truncating after degree `2 * m`, the vacuum eigenvalue `lam` of the
transfer matrix with weight `X ^ |s|` over the rational functions is such that
`(1 - X ^ (m + 1)) * lam` is regular at a primitive root of unity `ζ` of order `m + 1`, and its
value there is the sum over the configurations `t` with `m + 1` flipped spins of the square of the
sum of the all odd spanning trees of `t`. -/
theorem exists_eigenvalue_first_residue_sum_trees [DecidableEq E] {k : Type*} [Field k]
    [CharZero k]
    {m : ℕ} (hm : 1 ≤ m) (a b : E → V) {ζ : k} (hζ : IsPrimitiveRoot ζ (m + 1)) :
    ∃ (lam : MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ (2 * m + 1))
      (v : (V → ZMod 2) → MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ (2 * m + 1))
      (x : MvPolynomial E (TauCeti.RationalSpecialization.regularSubring ζ) ⧸
        idealOfVars E (TauCeti.RationalSpecialization.regularSubring ζ) ^ (2 * m + 1)),
      v 0 = 1 ∧ lam - 1 ∈ (idealOfVars E (RatFunc k)).map (Ideal.Quotient.mk _) ∧
      (diagonal (fun s : V → ZMod 2 ↦ (Ideal.Quotient.mk _ (C (RatFunc.X ^ hammingNorm s)) :
          MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ (2 * m + 1))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
          fun e ↦ (Ideal.Quotient.mk _ (X e) :
            MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ (2 * m + 1))]).mulVec v =
        lam • v ∧
      Ideal.quotientMap _
          (MvPolynomial.map (TauCeti.RationalSpecialization.regularSubring ζ).subtype)
          (MvPolynomial.idealOfVars_pow_le_comap_map _ _) x =
        Ideal.Quotient.mk _ (C (1 - RatFunc.X ^ (m + 1))) * lam ∧
      Ideal.quotientMap _ (MvPolynomial.map (TauCeti.RationalSpecialization.regularEval ζ))
          (MvPolynomial.idealOfVars_pow_le_comap_map _ _) x =
        Ideal.Quotient.mk _ (∑ t : V → ZMod 2 with hammingNorm t = m + 1, 𝒫[a, b, ζ, t] ^ 2) := by
  set R := TauCeti.RationalSpecialization.regularSubring ζ with hR
  set g := TauCeti.RationalSpecialization.regularEval ζ with hg
  let _ : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  set q : R := ⟨algebraMap (Polynomial k) (RatFunc k) Polynomial.X,
    TauCeti.RationalSpecialization.algebraMap_mem_regularSubring ζ _⟩ with hq
  have hgq : g q = ζ := by
    rw [hg, hq, TauCeti.RationalSpecialization.regularEval_algebraMap, Polynomial.eval_X]
  have hunit : IsUnit q := TauCeti.RationalSpecialization.isUnit_iff_regularEval_ne_zero.2
    (by rw [← hg, hgq]; exact hζ.ne_zero m.succ_ne_zero)
  have hgp : Units.map g.toMonoidHom hunit.unit = Units.mk0 ζ (hζ.ne_zero m.succ_ne_zero) :=
    Units.ext hgq
  have hp₁ (n : ℤ) (hn : ¬((m + 1 : ℕ) : ℤ) ∣ n) :
      IsUnit (((hunit.unit ^ n : Rˣ) : R) - 1) := by
    refine TauCeti.RationalSpecialization.isUnit_iff_regularEval_ne_zero.2 ?_
    have hpow : g ((hunit.unit ^ n : Rˣ) : R) =
        ((Units.mk0 ζ (hζ.ne_zero m.succ_ne_zero) ^ n : kˣ) : k) := by
      rw [← hgp, ← map_zpow]
      rfl
    have hζu : IsPrimitiveRoot (Units.mk0 ζ (hζ.ne_zero m.succ_ne_zero)) (m + 1) :=
      IsPrimitiveRoot.coe_units_iff.1 hζ
    rw [← hg, map_sub, map_one, sub_ne_zero, hpow, Ne, Units.val_eq_one,
      hζu.zpow_eq_one_iff_dvd]
    exact hn
  have hfq : R.subtype q = RatFunc.X := RatFunc.algebraMap_X
  obtain ⟨lam, v, x, S, T, hv0, hlam, hv, hT, hC, hS, h0, hx, hxg⟩ :=
    exists_eigenvalue_first_residue (R := R) hm a b hp₁ R.subtype (fun n hn h ↦ by
      rw [show R.subtype (hunit.unit : R) = RatFunc.X from hfq] at h
      have := congrArg RatFunc.intDegree h
      rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
        Polynomial.natDegree_X_pow, RatFunc.intDegree_one] at this
      exact hn (by exact_mod_cast this)) g (by
      rw [show g (hunit.unit : R) = ζ from hgq, hζ.pow_eq_one])
  refine ⟨lam, v, x, hv0, hlam, ?_, ?_, ?_⟩
  · simpa only [show R.subtype (hunit.unit : R) = RatFunc.X from hfq] using hv
  · simpa only [show R.subtype (hunit.unit : R) = RatFunc.X from hfq] using hx
  rw [hxg]
  exact sum_map_coupling_eq_sum_sq a b hζ g
    (show g (hunit.unit : R) = ζ from hgq) hT hS h0 hC

/-- At `exp (π i / r)` the tree sum of `t`, with `2 r` flipped spins, has all its coefficients of
the same sign `(-1) ^ (r - 1)`. -/
private lemma exists_nonneg_sum_trees [DecidableEq E] {ι : Type*} (a b : E → V) (dir : E → ι)
    (hdeg : ∀ v, #{e | a e = v ∨ b e = v} ≤ 4) {r : ℕ} (hr : 2 ≤ r) {t : V → ZMod 2}
    (ht : hammingNorm t = 2 * r) :
    ∃ c : Finset E → ℝ, (∀ F, 0 ≤ c F) ∧
      (∀ F : Finset E, (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t →
        (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) →
        (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
          (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) →
        #(F.image a ∪ F.image b) = #F + 1 → 0 < c F) ∧
      aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
          𝒫[a, b, Complex.exp (Real.pi * Complex.I / r), t] =
        (-1) ^ (r - 1) * ∑ F : Finset E with
          (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t ∧
            (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) ∧
            (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
              (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) ∧
            #(F.image a ∪ F.image b) = #F + 1,
          monomial (∑ e ∈ F, Finsupp.single (dir e) 1) (c F : ℂ) := by
  classical
  have key (F : Finset E) : ∃ c : ℝ, 0 ≤ c ∧
      ((∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t →
        (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) →
        (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
          (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) →
        #(F.image a ∪ F.image b) = #F + 1 → 0 < c ∧
        weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
          (fun D : Finset F ↦ Complex.exp (Real.pi * Complex.I / r) ^ hammingNorm (∑ e ∈ D,
              (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)) *
            Ring.inverse (1 - Complex.exp (Real.pi * Complex.I / r) ^ hammingNorm (∑ e ∈ D,
              (Pi.single (a e.val) 1 + Pi.single (b e.val) 1 : V → ZMod 2)))) univ =
          (-1) ^ (r - 1) * (c : ℂ)) := by
    by_cases h : (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t ∧
        (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) ∧
        (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
          (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) ∧ #(F.image a ∪ F.image b) = #F + 1
    swap
    · exact ⟨0, le_rfl, fun h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ h⟩
    obtain ⟨hFt, htouch, hsplit, hcard⟩ := h
    have himage := image_union_image_eq_support a b hFt htouch
    obtain ⟨c, hc, hW⟩ := Finset.exists_pos_weakOrderSum_boundary_exp a b F hsplit hcard hr
      (by rw [himage]; exact ht) (fun v hv ↦ by
        rw [hFt]
        rw [himage] at hv
        exact (mem_filter.1 hv).2)
      (fun v ↦ (card_le_card (filter_subset_filter _ (subset_univ F))).trans (hdeg v))
    exact ⟨c, hc.le, fun _ _ _ _ ↦ ⟨hc, hW⟩⟩
  choose c hc0 hc using key
  refine ⟨c, hc0, fun F h1 h2 h3 h4 ↦ (hc F h1 h2 h3 h4).1, ?_⟩
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun F hF ↦ ?_
  obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hF
  rw [map_mul, aeval_C, map_prod, (hc F h1 h2 h3 h4).2, monomial_sum_index]
  simp only [aeval_X, algebraMap_eq, map_mul, map_pow, map_neg, map_one]
  rw [mul_assoc]
  rfl

/-- **The first residue survives equal couplings** (Li, Li, Qi and Sun, proof of Proposition A.1):
give the bonds of each direction one variable. When no site has more than four bonds and some
configuration `t` of `2 r` flipped spins has an all odd spanning tree `F`, the sum of squares of the
tree sums at `exp (π i / r)` has a nonzero coefficient at the square of the monomial of `F`. -/
theorem coeff_aeval_sum_sq_trees_ne_zero [DecidableEq E] {ι : Type*} (a b : E → V) (dir : E → ι)
    (hdeg : ∀ v, #{e | a e = v ∨ b e = v} ≤ 4) {r : ℕ} (hr : 2 ≤ r) {t₀ : V → ZMod 2}
    (ht₀ : hammingNorm t₀ = 2 * r) {F₀ : Finset E}
    (hFt : ∑ e ∈ F₀, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = t₀)
    (htouch : ∀ e ∈ F₀, t₀ (a e) ≠ 0 ∧ t₀ (b e) ≠ 0)
    (hsplit : ∀ W : Finset V, (∀ e ∈ F₀, a e ∈ W ↔ b e ∈ W) →
      (∀ e ∈ F₀, a e ∈ W) ∨ ∀ e ∈ F₀, a e ∉ W)
    (hcard : #(F₀.image a ∪ F₀.image b) = #F₀ + 1) :
    (aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
      (∑ t : V → ZMod 2 with hammingNorm t = 2 * r,
        𝒫[a, b, Complex.exp (Real.pi * Complex.I / r), t] ^ 2)).coeff
      ((∑ e ∈ F₀, Finsupp.single (dir e) 1) + ∑ e ∈ F₀, Finsupp.single (dir e) 1) ≠ 0 := by
  classical
  have key (t : V → ZMod 2) (ht : hammingNorm t = 2 * r) :=
    exists_nonneg_sum_trees a b dir hdeg hr ht
  choose! c hc0 hcpos hc using key
  set n : Finset E → ι →₀ ℕ := fun F ↦ ∑ e ∈ F, Finsupp.single (dir e) 1 with hn
  set 𝒯 : (V → ZMod 2) → Finset (Finset E) := fun t ↦ univ.filter fun F ↦
    (∑ e ∈ F, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) = t ∧
      (∀ e ∈ F, t (a e) ≠ 0 ∧ t (b e) ≠ 0) ∧
      (∀ W : Finset V, (∀ e ∈ F, a e ∈ W ↔ b e ∈ W) →
        (∀ e ∈ F, a e ∈ W) ∨ ∀ e ∈ F, a e ∉ W) ∧
      #(F.image a ∪ F.image b) = #F + 1 with h𝒯
  have hsq : aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
      (∑ t : V → ZMod 2 with hammingNorm t = 2 * r,
        𝒫[a, b, Complex.exp (Real.pi * Complex.I / r), t] ^ 2) =
      ∑ t : V → ZMod 2 with hammingNorm t = 2 * r, ∑ F ∈ 𝒯 t, ∑ G ∈ 𝒯 t,
        monomial (n F + n G) ((c t F : ℂ) * c t G) := by
    rw [map_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [map_pow, hc t (mem_filter.1 ht).2, mul_pow, ← pow_mul, mul_comm (r - 1),
      pow_mul, neg_one_sq, one_pow, one_mul, sq, sum_mul_sum]
    simp only [monomial_mul_monomial, h𝒯, hn]
  have hreal : (aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
      (∑ t : V → ZMod 2 with hammingNorm t = 2 * r,
        𝒫[a, b, Complex.exp (Real.pi * Complex.I / r), t] ^ 2)).coeff (n F₀ + n F₀) =
      ((∑ t : V → ZMod 2 with hammingNorm t = 2 * r, ∑ F ∈ 𝒯 t, ∑ G ∈ 𝒯 t,
        if n F + n G = n F₀ + n F₀ then c t F * c t G else 0 : ℝ) : ℂ) := by
    rw [hsq]
    simp only [AddMonoidAlgebra.coeff_sum, sum_apply, coeff_monomial, Complex.ofReal_sum,
      apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
    exact sum_congr rfl fun t _ ↦ sum_congr rfl fun F _ ↦ sum_congr rfl fun G _ ↦
      if_congr eq_comm rfl rfl
  rw [hreal, Complex.ofReal_ne_zero]
  have hF₀ : F₀ ∈ 𝒯 t₀ := mem_filter.2 ⟨mem_univ _, hFt, htouch, hsplit, hcard⟩
  have hterm (t : V → ZMod 2) (ht : hammingNorm t = 2 * r) (F G : Finset E) :
      0 ≤ if n F + n G = n F₀ + n F₀ then c t F * c t G else 0 := by
    split_ifs
    exacts [mul_nonneg (hc0 t ht F) (hc0 t ht G), le_rfl]
  refine (sum_pos' (fun t ht ↦ sum_nonneg fun F _ ↦ sum_nonneg fun G _ ↦
    hterm t (mem_filter.1 ht).2 F G) ⟨t₀, mem_filter.2 ⟨mem_univ _, ht₀⟩, ?_⟩).ne'
  have hpos := hcpos t₀ ht₀ F₀ hFt htouch hsplit hcard
  refine sum_pos' (fun F _ ↦ sum_nonneg fun G _ ↦ hterm t₀ ht₀ F G) ⟨F₀, hF₀, ?_⟩
  refine sum_pos' (fun G _ ↦ hterm t₀ ht₀ F₀ G) ⟨F₀, hF₀, ?_⟩
  rw [ite_eq_left rfl]
  exact mul_pos hpos hpos

end Matrix
