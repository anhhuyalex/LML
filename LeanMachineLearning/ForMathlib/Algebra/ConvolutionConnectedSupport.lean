/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionIndependence

/-!
# Connected support of the generator of a convolution matrix

A monomial of the generator of the normal form cannot use two independent families of bonds: if its
bonds are those of two families which step in complementary factors of the states, it uses only one
of them. Here the states and bonds are arbitrary and the splitting is given by maps, so that it can
be applied to the connected components of the support of a monomial.

## Main results

* `Finset.sum_filter_prod_eq_of_injective`
* `Matrix.reindex_exp_conj_charge`
* `Matrix.forall_eq_zero_of_coeff_generator_of_splitting`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.3 (connected support).
-/

public section

open Finset Matrix MvPolynomial IsNilpotent

/-- A sum over sets of bonds only sees the bonds with a nonzero weight. -/
theorem Finset.sum_filter_prod_eq_of_injective {E F H A : Type*} [Fintype E] [Fintype F]
    [AddCommMonoid H] [DecidableEq H] [CommSemiring A] {f : F → E} (hf : Function.Injective f)
    (δ : E → H) (w : E → A) (hw : ∀ e ∉ Set.range f, w e = 0) (h : H) :
    (∑ b : Finset E with ∑ e ∈ b, δ e = h, ∏ e ∈ b, w e) =
      ∑ b : Finset F with ∑ x ∈ b, δ (f x) = h, ∏ x ∈ b, w (f x) := by
  classical
  have himage : (univ : Finset (Finset F)).image (fun b ↦ b.image f) ⊆ univ := subset_univ _
  rw [sum_filter, sum_filter, ← sum_subset himage, sum_image]
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_image hf.injOn, prod_image hf.injOn]
  · exact fun a _ b _ hab ↦ image_injective hf hab
  · intro b _ hb
    have : ∃ e ∈ b, e ∉ Set.range f := by
      by_contra! h'
      refine hb (mem_image.2 ⟨b.preimage f hf.injOn, mem_univ _, ?_⟩)
      rw [image_preimage, filter_eq_self.2 h']
    obtain ⟨e, he, hef⟩ := this
    rw [prod_eq_zero he (hw e hef), ite_self]

namespace Matrix

/-- The normal form and its generator transport along a bijection of the states. -/
theorem reindex_exp_conj_charge {A m n : Type*} [CommRing A] [Algebra ℚ A] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n) (d d' : n → A) (M S : Matrix n n A)
    (hS : IsNilpotent S) (hU : IsNilpotent (diagonal d' * (exp S * (diagonal d * M) *
      exp (-S)) - 1)) :
    (exp (S.submatrix e e) * (diagonal (d ∘ e) * M.submatrix e e) * exp (-S.submatrix e e) =
        (exp S * (diagonal d * M) * exp (-S)).submatrix e e) ∧
      log (diagonal (d' ∘ e) * (exp (S.submatrix e e) * (diagonal (d ∘ e) * M.submatrix e e) *
          exp (-S.submatrix e e))) =
        (log (diagonal d' * (exp S * (diagonal d * M) * exp (-S)))).submatrix e e := by
  set g := reindexAlgEquiv ℚ A e.symm with hg
  have happ (X : Matrix n n A) : g X = X.submatrix e e := rfl
  have hD (a : n → A) : g (diagonal a) = diagonal (a ∘ e) := by
    rw [happ, submatrix_diagonal_equiv]
  have hN : exp (S.submatrix e e) * (diagonal (d ∘ e) * M.submatrix e e) *
      exp (-S.submatrix e e) = (exp S * (diagonal d * M) * exp (-S)).submatrix e e := by
    rw [← happ (_ * _ * _), map_mul, map_mul, map_mul, IsNilpotent.map_exp hS,
      IsNilpotent.map_exp hS.neg, map_neg, hD]
    rfl
  refine ⟨hN, ?_⟩
  rw [hN, ← happ (log _), map_log hU g, map_mul, hD]
  rfl

variable {R A H H₁ H₂ E E₁ E₂ κ : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℚ A]
  [AddCommGroup H] [DecidableEq H] [Fintype H] [AddCommGroup H₁] [DecidableEq H₁] [Fintype H₁]
  [AddCommGroup H₂] [DecidableEq H₂] [Fintype H₂] [Fintype E] [Fintype E₁] [Fintype E₂]
  [AddCommGroup κ]

/-- The convolution matrix of the bonds with weights `w` and steps `δ`. -/
local notation "𝕄[" δ ", " w "]" => of fun s s' ↦ ∑ b with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, w e

omit [AddCommGroup κ] in
/-- Killing the other variables, the generator is that of the bonds in the range of `f`, computed
on the product of states. -/
private lemma map_generator_eq {N : ℕ} {A' : Type*} [CommRing A'] [Algebra ℚ A'] {I : Ideal A}
    {I' : Ideal A'} (hI : I ^ (N + 1) = ⊥) (hI' : I' ^ (N + 1) = ⊥) {c : H → κ} {d : H → Aˣ}
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : A) - d s)) {S : Matrix H H A}
    (hS : ∀ s s', S s s' ∈ I) (h0 : ∀ s s', c s = c s' → S s s' = 0) {δ : E → H} {w : E → A}
    (hw : ∀ e, w e ∈ I)
    (hC : ∀ s s', c s ≠ c s' → (exp S * (diagonal (fun s ↦ (d s : A)) * 𝕄[δ, w]) *
      exp (-S)) s s' = 0)
    (eH : H ≃+ H₁ × H₂) {f : E₁ ⊕ E₂ → E} (hf : Function.Injective f) {δ' : E₁ ⊕ E₂ → H₁ × H₂}
    (hδ : ∀ x, eH (δ (f x)) = δ' x) {c' : H₁ × H₂ → κ} (hc : ∀ s, c' (eH s) = c s)
    {d' : H₁ × H₂ → A'} {w' : E₁ ⊕ E₂ → A'} {S' : Matrix _ _ A'}
    (hS' : ∀ p q, S' p q ∈ I') (h0' : ∀ p q, c' p = c' q → S' p q = 0)
    (hC' : ∀ p q, c' p ≠ c' q →
      (exp S' * (diagonal d' * 𝕄[δ', w']) * exp (-S')) p q = 0)
    (φ : A →+* A) (ψ : A' →+* A) (hφ : ∀ a ∈ I, φ a ∈ I) (hψ : ∀ a ∈ I', ψ a ∈ I)
    (hφd : ∀ s, φ (d s) = d s) (hψd : ∀ s, ψ (d' (eH s)) = d s)
    (hφw : ∀ e ∉ Set.range f, φ (w e) = 0) (hψw : ∀ x, ψ (w' x) = φ (w (f x))) {e' : H → A}
    {e'' : H₁ × H₂ → A'} (hφe : ∀ s, φ (e' s) = e' s) (hψe : ∀ s, ψ (e'' (eH s)) = e' s)
    (hU : IsNilpotent (diagonal e' * (exp S * (diagonal (fun s ↦ (d s : A)) * 𝕄[δ, w]) *
      exp (-S)) - 1))
    (hU' : IsNilpotent (diagonal e'' * (exp S' * (diagonal d' * 𝕄[δ', w']) * exp (-S')) - 1))
    (s s' : H) :
    φ (log (diagonal e' * (exp S * (diagonal (fun s ↦ (d s : A)) * 𝕄[δ, w]) * exp (-S))) s s') =
      ψ (log (diagonal e'' * (exp S' * (diagonal d' * 𝕄[δ', w']) * exp (-S'))) (eH s) (eH s')) := by
  set D : Matrix H H A := diagonal fun s ↦ (d s : A) with hD
  set Mφ : Matrix H H A := 𝕄[δ, fun e ↦ φ (w e)] with hMφdef
  have hMφ : (𝕄[δ, w]).map φ = Mφ := by
    ext s s'
    simp only [hMφdef, map_apply, of_apply, map_sum, map_prod]
  have hMψ : ((𝕄[δ', w']).map ψ).submatrix eH eH = Mφ := by
    ext s s'
    simp only [hMφdef, submatrix_apply, map_apply, of_apply, map_sum, map_prod, hψw]
    rw [sum_filter_prod_eq_of_injective hf δ _ hφw]
    refine sum_congr (filter_congr fun b _ ↦ ?_) fun _ _ ↦ rfl
    rw [← map_sub eH, ← eH.injective.eq_iff, map_sum]
    simp only [hδ]
  have hDφ : D.map φ = D := by
    rw [hD, diagonal_map (map_zero φ)]
    exact congrArg diagonal (funext hφd)
  have hDψ : (diagonal fun p ↦ ψ (d' p)).submatrix eH eH = D := by
    rw [hD]
    exact (submatrix_diagonal_equiv _ eH.toEquiv).trans (congrArg diagonal (funext hψd))
  have hdψ : (fun p ↦ ψ (d' p)) ∘ eH = fun s ↦ (d s : A) := funext hψd
  have heψ : (fun p ↦ ψ (e'' p)) ∘ eH = e' := funext hψe
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  have hn' : IsNilpotent S' := isNilpotent_of_forall_mem hI' hS'
  have hnψ : IsNilpotent (S'.map ψ) := hn'.map ψ.mapMatrix
  have hUψ : IsNilpotent (diagonal (fun p ↦ ψ (e'' p)) * (exp (S'.map ψ) *
      (diagonal (fun p ↦ ψ (d' p)) * (𝕄[δ', w']).map ψ) * exp (-S'.map ψ)) - 1) := by
    have h := hU'.map ψ.mapMatrix
    simp only [map_sub, map_mul, map_one, IsNilpotent.map_exp hn', IsNilpotent.map_exp hn'.neg,
      map_neg, RingHom.mapMatrix_apply] at h
    rwa [diagonal_map (map_zero ψ), diagonal_map (map_zero ψ)] at h
  have hsolφ := exp_conj_charge_map hI hS h0 hC φ hφ
  have hsolψ := exp_conj_charge_map hI' hS' h0' hC' ψ hψ
  have hre := reindex_exp_conj_charge eH.toEquiv (fun p ↦ ψ (d' p)) (fun p ↦ ψ (e'' p))
    ((𝕄[δ', w']).map ψ) (S'.map ψ) hnψ hUψ
  simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, hdψ, heψ, hMψ] at hre
  have huniq : S.map φ = (S'.map ψ).submatrix eH eH := by
    have hwφ (e : E) : φ (w e) ∈ I := hφ _ (hw e)
    refine (existsUnique_exp_conj_convolution δ (fun e ↦ φ (w e)) hI hwφ hd).unique
      ⟨hsolφ.1, hsolφ.2.1, fun a b h ↦ ?_⟩ ⟨fun a b ↦ hsolψ.1 _ _, fun a b h ↦ ?_, fun a b h ↦ ?_⟩
    · have h' := hsolφ.2.2 a b h
      rwa [hMφ, show φ ∘ (fun s ↦ (d s : A)) = fun s ↦ (d s : A) from funext hφd] at h'
    · exact hsolψ.2.1 _ _ (by rwa [hc, hc])
    · rw [hre.1]
      exact hsolψ.2.2 _ _ (by rwa [hc, hc])
  have h1 := map_log_normalForm φ (diagonal e') D (𝕄[δ, w]) S hn hU
  have h2 := map_log_normalForm ψ (diagonal e'') (diagonal d') (𝕄[δ', w']) S' hn' hU'
  rw [diagonal_map (map_zero φ), hDφ, hMφ, huniq, show (fun k ↦ φ (e' k)) = e' from funext hφe,
    hre.2] at h1
  rw [diagonal_map (map_zero ψ), diagonal_map (map_zero ψ)] at h2
  rw [← h2] at h1
  exact congrFun₂ h1 s s'

omit [Algebra ℚ R] [AddCommGroup κ] in
/-- A monomial of the generator which only uses bonds in the range of `f` is a monomial of the
generator computed on the product of states. -/
private lemma coeff_eq_of_generator_eq {N : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    {c : H → κ} {d : H → Rˣ} (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s))
    {S : Matrix H H A} (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', c s = c s' → S s s' = 0) {δ : E → H}
    (hC : ∀ s s', c s ≠ c s' → (exp S * (diagonal (fun s ↦ π (C (d s : R))) *
      𝕄[δ, fun e ↦ π (X e)]) * exp (-S)) s s' = 0)
    (eH : H ≃+ H₁ × H₂) {f : E₁ ⊕ E₂ → E} (hf : Function.Injective f) {δ' : E₁ ⊕ E₂ → H₁ × H₂}
    (hδ : ∀ x, eH (δ (f x)) = δ' x) {c' : H₁ × H₂ → κ} (hc : ∀ s, c' (eH s) = c s)
    {d' : H₁ × H₂ → Rˣ} (hdd : ∀ s, d' (eH s) = d s) {A' : Type*} [CommRing A'] [Algebra ℚ A']
    {π' : MvPolynomial (E₁ ⊕ E₂) R →+* A'} (hπ' : Function.Surjective π')
    (hker' : RingHom.ker π' = idealOfVars (E₁ ⊕ E₂) R ^ (N + 1)) {S' : Matrix _ _ A'}
    (hS' : ∀ p q, S' p q ∈ (idealOfVars (E₁ ⊕ E₂) R).map π')
    (h0' : ∀ p q, c' p = c' q → S' p q = 0)
    (hC' : ∀ p q, c' p ≠ c' q → (exp S' * (diagonal (fun p ↦ π' (C (d' p : R))) *
      𝕄[δ', fun x ↦ π' (X x)]) * exp (-S')) p q = 0)
    {s s' : H} {p : MvPolynomial E R}
    (hp : π p = (log (diagonal (fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R))) *
      (exp S * (diagonal (fun s ↦ π (C (d s : R))) * 𝕄[δ, fun e ↦ π (X e)]) * exp (-S))) :
        Matrix H H A) s s')
    {g : MvPolynomial (E₁ ⊕ E₂) R}
    (hg : π' g = (log (diagonal (fun p ↦ π' (C (((d' p)⁻¹ : Rˣ) : R))) *
      (exp S' * (diagonal (fun p ↦ π' (C (d' p : R))) * 𝕄[δ', fun x ↦ π' (X x)]) * exp (-S'))) :
        Matrix (H₁ × H₂) (H₁ × H₂) A') (eH s) (eH s'))
    {ν : E →₀ ℕ} (hν : ν.degree ≤ N) (hsupp : ↑ν.support ⊆ Set.range f) :
    p.coeff ν = (rename f g).coeff ν := by
  classical
  have hI : (idealOfVars E R).map π ^ (N + 1) = ⊥ := Ideal.map_pow_eq_bot_of_le_ker π hker.ge
  have hI' := Ideal.map_pow_eq_bot_of_le_ker π' hker'.ge
  have hX (e : E) : π (X e) ∈ (idealOfVars E R).map π :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)
  obtain ⟨ρ, hρ, hρX, hρC, hρI⟩ := MvPolynomial.exists_setZero_hom (R := R) hf
  obtain ⟨φ, hφ, hφI⟩ := MvPolynomial.exists_truncation_hom hπ hker hker ρ hρI
  have hren : (idealOfVars (E₁ ⊕ E₂) R).map (rename f : _ →ₐ[R] _).toRingHom ≤
      idealOfVars E R := by
    refine (Ideal.map_span (rename f : _ →ₐ[R] _).toRingHom _).le.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨f x, (rename_X f x).symm⟩
  obtain ⟨ψ, hψ, hψI⟩ := MvPolynomial.exists_truncation_hom hπ' hker' hker _ hren
  replace hψ : ∀ q, ψ (π' q) = π (rename f q) := hψ
  have hφ0 (e : E) (he : e ∉ Set.range f) : φ (π (X e)) = 0 := by
    rw [hφ, hρ, killCompl, aeval_X, dite_eq_right he, map_zero, map_zero]
  have hφC (r : R) : φ (π (C r)) = π (C r) := by rw [hφ, hρC]
  have hψC (r : R) : ψ (π' (C r)) = π (C r) := by rw [hψ, rename_C]
  let dA : H → Aˣ := fun s ↦ Units.map (π.comp C).toMonoidHom (d s)
  have hdA (a b : H) (h : c a ≠ c b) : IsUnit ((dA b : A) - dA a) := by
    change IsUnit (π (C (d b : R)) - π (C (d a : R)))
    rw [← map_sub, ← map_sub]
    exact ((hd a b h).map C).map π
  have hM : ∀ i j, (𝕄[δ, fun e ↦ π (X e)] - 1 : Matrix H H A) i j ∈ (idealOfVars E R).map π :=
    convolution_sub_one_mem δ _ hX
  have hM' : ∀ i j, (𝕄[δ', fun x ↦ π' (X x)] - 1 : Matrix _ _ A') i j ∈
      (idealOfVars (E₁ ⊕ E₂) R).map π' :=
    convolution_sub_one_mem δ' _ fun x ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨x, rfl⟩)
  have hU := isNilpotent_diagonal_inv_mul_exp_conj_sub_one
    (d := dA) hI hM hS
  have hU' := isNilpotent_diagonal_inv_mul_exp_conj_sub_one
    (d := fun p ↦ Units.map (π'.comp C).toMonoidHom (d' p)) hI' hM' hS'
  have h := map_generator_eq (d := dA) hI hI' hdA hS h0 hX hC eH hf hδ hc
    (d' := fun p ↦ π' (C (d' p : R))) hS' h0' hC' φ ψ hφI hψI (fun s ↦ hφC _)
    (fun s ↦ by rw [hψC, hdd]; rfl) hφ0
    (fun x ↦ by rw [hψ, rename_X, hφ, hρX]) (e' := fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R)))
    (e'' := fun p ↦ π' (C (((d' p)⁻¹ : Rˣ) : R))) (fun s ↦ hφC _)
    (fun s ↦ by rw [hψC, hdd]) hU hU' s s'
  change φ ((log (diagonal (fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R))) *
    (exp S * (diagonal (fun s ↦ π (C (d s : R))) * 𝕄[δ, fun e ↦ π (X e)]) * exp (-S))) :
      Matrix H H A) s s') = _ at h
  rw [← hp, ← hg, hφ, hψ, hρ, ← sub_eq_zero, ← map_sub, ← map_sub, ← RingHom.mem_ker, hker] at h
  have h' := (mem_pow_idealOfVars_iff' _ _).1 h ν (by omega)
  rw [map_sub, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero] at h'
  obtain ⟨ν', rfl⟩ : ∃ ν', Finsupp.mapDomain f ν' = ν :=
    ⟨ν.comapDomain f hf.injOn, Finsupp.mapDomain_comapDomain f hf ν hsupp⟩
  rw [coeff_rename_mapDomain f hf, coeff_killCompl] at h'
  rw [coeff_rename_mapDomain f hf, h']
  exact coeff_rename_mapDomain f hf g ν'

omit [Fintype H₁] [Fintype H₂] [Fintype E₁] [Fintype E₂] [DecidableEq H₁] [DecidableEq H₂]
  [AddCommGroup κ] in
/-- **Connected support** (Li, Li, Qi and Sun, Lemma A.3): if the bonds `f (inl e)` and `f (inr e)`
step in complementary factors of the states, a monomial of the generator which only uses bonds in
the range of `f` cannot use both kinds. -/
theorem forall_eq_zero_of_coeff_generator_of_splitting [Finite H₁] [Finite H₂] [Finite E₁]
    [Finite E₂] [Add κ] [IsCancelAdd κ] {N : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    {c : H → κ} {d : H → Rˣ} (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s))
    {S : Matrix H H A} (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', c s = c s' → S s s' = 0) {δ : E → H}
    (hC : ∀ s s', c s ≠ c s' → (exp S * (diagonal (fun s ↦ π (C (d s : R))) *
      𝕄[δ, fun e ↦ π (X e)]) * exp (-S)) s s' = 0)
    (eH : H ≃+ H₁ × H₂) {f : E₁ ⊕ E₂ → E} (hf : Function.Injective f) {δ₁ : E₁ → H₁}
    {δ₂ : E₂ → H₂}
    (hδ : ∀ x, eH (δ (f x)) = Sum.elim (fun e ↦ (δ₁ e, 0)) (fun e ↦ (0, δ₂ e)) x)
    {c₁ : H₁ → κ} {c₂ : H₂ → κ} (hc : ∀ p, c (eH.symm p) = c₁ p.1 + c₂ p.2)
    {d₁ : H₁ → Rˣ} {d₂ : H₂ → Rˣ} (hdd : ∀ p, d (eH.symm p) = d₁ p.1 * d₂ p.2)
    {s s' : H} {p : MvPolynomial E R}
    (hp : π p = (log (diagonal (fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R))) *
      (exp S * (diagonal (fun s ↦ π (C (d s : R))) * 𝕄[δ, fun e ↦ π (X e)]) * exp (-S))) :
        Matrix H H A) s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : p.coeff ν ≠ 0) (hsupp : ↑ν.support ⊆ Set.range f) :
    (∀ e, ν (f (.inr e)) = 0) ∨ ∀ e, ν (f (.inl e)) = 0 := by
  classical
  have := Fintype.ofFinite H₁
  have := Fintype.ofFinite H₂
  have := Fintype.ofFinite E₁
  have := Fintype.ofFinite E₂
  -- the system of the bonds in the range of `f`, on the product of states
  set π' := Ideal.Quotient.mk (idealOfVars (E₁ ⊕ E₂) R ^ (N + 1)) with hπ'
  have hker' : RingHom.ker π' = idealOfVars (E₁ ⊕ E₂) R ^ (N + 1) := Ideal.mk_ker
  have hd' (p q : H₁ × H₂) (h : c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2) :
      IsUnit ((d₁ q.1 : R) * d₂ q.2 - d₁ p.1 * d₂ p.2) := by
    have h' := hd (eH.symm p) (eH.symm q) (by rwa [hc, hc])
    simpa only [hdd, Units.val_mul] using h'
  set δ' : E₁ ⊕ E₂ → H₁ × H₂ := Sum.elim (fun e ↦ (δ₁ e, 0)) (fun e ↦ (0, δ₂ e)) with hδ'
  obtain ⟨S', ⟨hS', h0', hC'⟩, -⟩ := existsUnique_exp_conj_convolution δ'
    (fun x ↦ π' (X x)) (I := (idealOfVars (E₁ ⊕ E₂) R).map π') (N := N)
    (c := fun p ↦ c₁ p.1 + c₂ p.2)
    (d := fun p ↦ Units.map (π'.comp C).toMonoidHom (d₁ p.1 * d₂ p.2))
    (Ideal.map_pow_eq_bot_of_le_ker π' hker'.ge)
    (fun e ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩))
    (fun p q h ↦ by
      change IsUnit (π' (C ((d₁ q.1 * d₂ q.2 : Rˣ) : R)) - π' (C ((d₁ p.1 * d₂ p.2 : Rˣ) : R)))
      rw [← map_sub, ← map_sub, Units.val_mul, Units.val_mul]
      exact ((hd' p q h).map C).map π')
  set W' : Matrix (H₁ × H₂) (H₁ × H₂) (MvPolynomial (E₁ ⊕ E₂) R ⧸
      idealOfVars (E₁ ⊕ E₂) R ^ (N + 1)) :=
    log (diagonal (fun p ↦ π' (C (((d₁ p.1 * d₂ p.2)⁻¹ : Rˣ) : R))) *
      (exp S' * (diagonal (fun p ↦ π' (C ((d₁ p.1 * d₂ p.2 : Rˣ) : R))) *
        𝕄[δ', fun x ↦ π' (X x)]) * exp (-S'))) with hW'
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := idealOfVars (E₁ ⊕ E₂) R ^ (N + 1))
    (W' (eH s) (eH s'))
  have hcoeffg := coeff_eq_of_generator_eq π hπ hker hd hS h0 hC eH hf (δ' := δ') (fun x ↦ hδ x)
    (c' := fun p ↦ c₁ p.1 + c₂ p.2) (fun s ↦ by rw [← hc, eH.symm_apply_apply])
    (d' := fun p ↦ d₁ p.1 * d₂ p.2) (fun s ↦ by rw [← hdd, eH.symm_apply_apply])
    Ideal.Quotient.mk_surjective hker' hS' h0' hC' hp hg hν hsupp
  obtain ⟨ν', rfl⟩ : ∃ ν', Finsupp.mapDomain f ν' = ν :=
    ⟨ν.comapDomain f hf.injOn, Finsupp.mapDomain_comapDomain f hf ν hsupp⟩
  rw [coeff_rename_mapDomain f hf] at hcoeffg
  have hD : (fun p : H₁ × H₂ ↦ π' (C (d₁ p.1 : R)) * π' (C (d₂ p.2 : R))) =
      fun p ↦ π' (C ((d₁ p.1 * d₂ p.2 : Rˣ) : R)) :=
    funext fun p ↦ by rw [Units.val_mul, map_mul, map_mul]
  have hD' : (fun p : H₁ × H₂ ↦ π' (C (((d₁ p.1)⁻¹ : Rˣ) : R)) * π' (C (((d₂ p.2)⁻¹ : Rˣ) : R))) =
      fun p ↦ π' (C (((d₁ p.1 * d₂ p.2)⁻¹ : Rˣ) : R)) :=
    funext fun p ↦ by rw [mul_inv, Units.val_mul, map_mul, map_mul]
  have hmix := forall_inl_or_inr_eq_zero_of_coeff_generator_convolution_ne_zero δ₁ δ₂ π'
    Ideal.Quotient.mk_surjective hker' (c₁ := c₁) (c₂ := c₂) (d₁ := d₁) (d₂ := d₂) hd' hS'
    h0' (p := eH s) (q := eH s') (f := g) (ν := ν') (fun a b h ↦ by rw [hD]; exact hC' a b h)
    (by rw [hD, hD']; exact hg) (by rwa [Finsupp.degree_mapDomain] at hν) (hcoeffg ▸ hcoeff)
  simpa only [Finsupp.mapDomain_apply_of_injective hf] using hmix

end Matrix
