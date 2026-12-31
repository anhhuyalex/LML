/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionBlockDiagonalization
public import LeanMachineLearning.ForMathlib.Algebra.NormalFormGenerator
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The boundary grading of the normal form of a convolution matrix

Take one variable for each bond, and a ring `A` presented as the polynomials truncated above degree
`N`: a surjection `π` from the polynomials onto `A` with kernel the `N + 1`st power of the ideal of
the variables, for instance the quotient map. A monomial of the
entry `(s, s')` of the normal form conjugator carries `s` to `s'`: the steps of its bonds, counted
with multiplicity, add up to `s' - s`. The proof compares two maps into the group algebra of the
group of states, so no characters or roots of unity are needed.

## Main results

* `Matrix.weight_eq_of_coeff_exp_conj_convolution_ne_zero`
* `Matrix.weight_eq_of_coeff_generator_convolution_ne_zero`
* `MvPolynomial.exists_grading_hom`, `MvPolynomial.weight_eq_of_coeff_ne_zero_of_grading`
* `MvPolynomial.exists_truncation_hom`, `Ideal.map_pow_eq_bot_of_le_ker`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.3 (boundary multigrading).
-/

public section

open Finset Matrix MvPolynomial

/-- The image of an ideal under a homomorphism which kills its `n`th power is nilpotent. -/
theorem Ideal.map_pow_eq_bot_of_le_ker {P T : Type*} [CommRing P] [CommRing T] (f : P →+* T)
    {I : Ideal P} {n : ℕ} (h : I ^ n ≤ RingHom.ker f) : I.map f ^ n = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
  exact h

/-- A homomorphism which maps an ideal into a nilpotent one vanishes on a power of it. -/
private lemma eq_zero_of_mem_pow_of_map_le {P T : Type*} [CommRing P] [CommRing T] (f : P →+* T)
    {I : Ideal P} {J : Ideal T} {n : ℕ} (hI : I.map f ≤ J) (hJ : J ^ n = ⊥) :
    ∀ a ∈ I ^ n, f a = 0 := fun a ha ↦ by
  have h := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at h
  simpa only [hJ, Ideal.mem_bot] using Ideal.pow_right_mono hI n h

variable {R A H E : Type*} [CommRing R] [CommRing A] [AddCommGroup H] (δ : E → H)

/-- A substitution of variables which preserves the ideal of the variables descends to the
truncated polynomials. -/
theorem MvPolynomial.exists_truncation_hom {R σ τ A₁ A₂ : Type*} [CommRing R] [CommRing A₁]
    [CommRing A₂] {N : ℕ}
    {π₁ : MvPolynomial σ R →+* A₁} (hπ₁ : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = idealOfVars σ R ^ (N + 1)) {π₂ : MvPolynomial τ R →+* A₂}
    (hker₂ : RingHom.ker π₂ = idealOfVars τ R ^ (N + 1))
    (g : MvPolynomial σ R →+* MvPolynomial τ R) (hg : (idealOfVars σ R).map g ≤ idealOfVars τ R) :
    ∃ h : A₁ →+* A₂, (∀ p, h (π₁ p) = π₂ (g p)) ∧
      ∀ a ∈ (idealOfVars σ R).map π₁, h a ∈ (idealOfVars τ R).map π₂ := by
  have hk : RingHom.ker π₁ ≤ RingHom.ker (π₂.comp g) := fun a ha ↦ by
    have h := (Ideal.map_pow g _ (N + 1)).le (Ideal.mem_map_of_mem g (hker₁ ▸ ha))
    have h' := Ideal.pow_right_mono hg (N + 1) h
    rwa [← hker₂] at h'
  have hlift (p) : RingHom.liftOfSurjective π₁ hπ₁ ⟨π₂.comp g, hk⟩ (π₁ p) = π₂ (g p) :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨_, hlift, fun a ha ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective π₁ hπ₁).1 ha
  rw [hlift]
  exact Ideal.mem_map_of_mem _ (hg (Ideal.mem_map_of_mem g hp))

/-- Grading a polynomial by the steps of its monomials: the coefficient at `h` is the image of the
weighted homogeneous part of weight `h`. -/
private lemma coeff_eval₂_single (π : MvPolynomial E R →+* A) (p : MvPolynomial E R) (h : H) :
    (eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp (π.comp C))
      (fun e ↦ AddMonoidAlgebra.single (δ e) (π (X e))) p).coeff h =
      π (weightedHomogeneousComponent δ h p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial ν r =>
    have hmon : eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp (π.comp C))
        (fun e ↦ AddMonoidAlgebra.single (δ e) (π (X e))) (monomial ν r) =
        AddMonoidAlgebra.single (Finsupp.weight δ ν) (π (monomial ν r)) := by
      rw [eval₂Hom_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
      simp only [AddMonoidAlgebra.single_pow, map_pow]
      rw [AddMonoidAlgebra.prod_single, Finsupp.weight_apply, Finsupp.sum]
      change AddMonoidAlgebra.single 0 (π (C r)) * AddMonoidAlgebra.single _ _ = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add]
    rw [hmon, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial δ ν r rfl),
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hh : h = Finsupp.weight δ ν
    · simp [hh]
    · simp [hh]
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]

/-- The substitution of `u ^ δ e * X e` for `X e` in the truncated polynomials, with values in the
group algebra of the states. -/
theorem MvPolynomial.exists_grading_hom {N : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) :
    ∃ φ : A →+* AddMonoidAlgebra A H,
      (∀ p h, (φ (π p)).coeff h = π (weightedHomogeneousComponent δ h p)) ∧
      (∀ r : R, φ (π (C r)) = AddMonoidAlgebra.single 0 (π (C r))) ∧
      (∀ e, φ (π (X e)) = AddMonoidAlgebra.single (δ e) (π (X e))) ∧
      ∀ a ∈ (idealOfVars E R).map π, φ a ∈ ((idealOfVars E R).map π).map
        (AddMonoidAlgebra.singleZeroRingHom : A →+* AddMonoidAlgebra A H) := by
  set ψ : A →+* AddMonoidAlgebra A H := AddMonoidAlgebra.singleZeroRingHom with hψ
  set I : Ideal A := (idealOfVars E R).map π with hIdef
  obtain ⟨φ₀, hφ₀⟩ : ∃ f : MvPolynomial E R →+* AddMonoidAlgebra A H,
      f = eval₂Hom (ψ.comp (π.comp C)) (fun e ↦ AddMonoidAlgebra.single (δ e) (π (X e))) :=
    ⟨_, rfl⟩
  have hC (r : R) : φ₀ (C r) = AddMonoidAlgebra.single 0 (π (C r)) := by
    rw [hφ₀, coe_eval₂Hom, eval₂_C, hψ]
    rfl
  have hX (e : E) : φ₀ (X e) = AddMonoidAlgebra.single (δ e) (π (X e)) := by
    rw [hφ₀, coe_eval₂Hom, eval₂_X]
  have hI : (idealOfVars E R).map φ₀ ≤ I.map ψ := by
    refine (Ideal.map_span φ₀ _).le.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    have h : AddMonoidAlgebra.single (δ e) (π (X e)) =
        AddMonoidAlgebra.single (δ e) 1 * ψ (π (X e)) := by
      change _ = AddMonoidAlgebra.single (δ e) 1 * AddMonoidAlgebra.single 0 (π (X e))
      rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [hX, h]
    exact Ideal.mul_mem_left _ _ <| Ideal.mem_map_of_mem _ <| Ideal.mem_map_of_mem _ <|
      Ideal.subset_span ⟨e, rfl⟩
  have h0 : I.map ψ ^ (N + 1) = ⊥ := by
    have h : I ^ (N + 1) = ⊥ := Ideal.map_pow_eq_bot_of_le_ker π hker.ge
    rw [← Ideal.map_pow, h, Ideal.map_bot]
  have hk : RingHom.ker π ≤ RingHom.ker φ₀ := fun a ha ↦
    eq_zero_of_mem_pow_of_map_le φ₀ hI h0 a (hker ▸ ha)
  have hlift (p) : RingHom.liftOfSurjective π hπ ⟨φ₀, hk⟩ (π p) = φ₀ p :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨RingHom.liftOfSurjective π hπ ⟨φ₀, hk⟩, fun p h ↦ ?_, fun r ↦ (hlift _).trans (hC r),
    fun e ↦ (hlift _).trans (hX e), fun a ha ↦ ?_⟩
  · rw [hlift, hφ₀, hψ, coeff_eval₂_single]
  · obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 ha
    rw [hlift]
    exact hI (Ideal.mem_map_of_mem _ hp)

/-- A monomial of degree at most `N` of an element which the grading substitution multiplies by
`u ^ h` has bonds whose steps add up to `h`. -/
theorem MvPolynomial.weight_eq_of_coeff_ne_zero_of_grading {N : ℕ} {π : MvPolynomial E R →+* A}
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) {φ : A →+* AddMonoidAlgebra A H}
    (hφ : ∀ p h, (φ (π p)).coeff h = π (weightedHomogeneousComponent δ h p)) {h : H} {a : A}
    (ha : φ a = AddMonoidAlgebra.single h a) {p : MvPolynomial E R} (hp : π p = a) {ν : E →₀ ℕ}
    (hν : ν.degree ≤ N) (hcoeff : p.coeff ν ≠ 0) : Finsupp.weight δ ν = h := by
  classical
  by_contra hne
  have h' := congrArg (fun x : AddMonoidAlgebra A H ↦ x.coeff (Finsupp.weight δ ν)) ha
  simp only [AddMonoidAlgebra.coeff_single] at h'
  rw [← hp, hφ, Finsupp.single_eq_of_ne hne, ← RingHom.mem_ker, hker,
    mem_pow_idealOfVars_iff] at h'
  refine absurd (h' ν ?_) (by omega)
  rw [mem_support_iff, coeff_weightedHomogeneousComponent, ite_eq_left rfl]
  exact hcoeff

namespace Matrix

variable {κ : Type*} [Algebra ℚ A] [DecidableEq H] [Fintype H] [Fintype E]

/-- The grading substitution multiplies the entry `(s, s')` of the normal form conjugator by
`u ^ (s' - s)`. -/
theorem map_grading_exp_conj_convolution {N : ℕ} {π : MvPolynomial E R →+* A}
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) {c : H → κ} {d : H → Rˣ}
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s)) {S : Matrix H H A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', c s = c s' → S s s' = 0)
    (hC : ∀ s s', c s ≠ c s' → (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
      of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)) *
      IsNilpotent.exp (-S)) s s' = 0)
    {φ : A →+* AddMonoidAlgebra A H}
    (hφC : ∀ r : R, φ (π (C r)) = AddMonoidAlgebra.single 0 (π (C r)))
    (hφX : ∀ e, φ (π (X e)) = AddMonoidAlgebra.single (δ e) (π (X e)))
    (hφI : ∀ a ∈ (idealOfVars E R).map π, φ a ∈ ((idealOfVars E R).map π).map
      (AddMonoidAlgebra.singleZeroRingHom : A →+* AddMonoidAlgebra A H))
    (s s' : H) : φ (S s s') = AddMonoidAlgebra.single (s' - s) (S s s') := by
  classical
  set ψ : A →+* AddMonoidAlgebra A H := AddMonoidAlgebra.singleZeroRingHom with hψ
  set I : Ideal A := (idealOfVars E R).map π with hIdef
  have hI : I ^ (N + 1) = ⊥ := Ideal.map_pow_eq_bot_of_le_ker π hker.ge
  have hJ : I.map ψ ^ (N + 1) = ⊥ := by rw [← Ideal.map_pow, hI, Ideal.map_bot]
  let χ : AddChar H (AddMonoidAlgebra A H) :=
    { toFun := fun h ↦ AddMonoidAlgebra.single h 1
      map_zero_eq_one' := rfl
      map_add_eq_mul' := fun a b ↦ by rw [AddMonoidAlgebra.single_mul_single, one_mul] }
  have hsingle (h : H) (a : A) : AddMonoidAlgebra.single h a = χ h * ψ a := by
    change _ = AddMonoidAlgebra.single h 1 * AddMonoidAlgebra.single 0 a
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hX (e : E) : π (X e) ∈ I := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)
  rw [hsingle]
  refine map_exp_conj_convolution (A := A) δ (fun e ↦ π (X e))
    (d := fun s ↦ Units.map (π.comp C).toMonoidHom (d s)) (c := c) hI hJ hX
    (fun a b h ↦ ?_) hS h0 hC φ ψ hφI (fun a ha ↦ Ideal.mem_map_of_mem _ ha)
    (fun a ↦ hφC _) χ (fun e ↦ (hφX e).trans (hsingle _ _)) s s'
  change IsUnit (π (C (d b : R)) - π (C (d a : R)))
  rw [← map_sub, ← map_sub]
  exact ((hd a b h).map C).map π

omit [Algebra ℚ A] [DecidableEq H] [Fintype H] [Fintype E] in
private lemma single_mul_singleZero_mul_single (i j : H) (a : A) :
    AddMonoidAlgebra.single (-i) 1 * AddMonoidAlgebra.singleZeroRingHom a *
      AddMonoidAlgebra.single j (1 : A) = AddMonoidAlgebra.single (j - i) a := by
  change AddMonoidAlgebra.single (-i) 1 * AddMonoidAlgebra.single 0 a *
    AddMonoidAlgebra.single j 1 = _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
    mul_one, neg_add_eq_sub]

omit [Algebra ℚ A] [Fintype E] in
private lemma diagonal_single_neg_mul_diagonal_single :
    diagonal (fun s : H ↦ AddMonoidAlgebra.single (-s) (1 : A)) *
      diagonal (fun s ↦ AddMonoidAlgebra.single s 1) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext s
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, AddMonoidAlgebra.one_def]

omit [Algebra ℚ A] in
/-- The grading substitution conjugates the convolution matrix by the values of the character. -/
private lemma map_convolution_grading {π : MvPolynomial E R →+* A}
    {φ : A →+* AddMonoidAlgebra A H}
    (hφX : ∀ e, φ (π (X e)) = AddMonoidAlgebra.single (δ e) (π (X e))) :
    (of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)).map φ =
      diagonal (fun s : H ↦ AddMonoidAlgebra.single (-s) (1 : A)) *
        (of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)).map
          (AddMonoidAlgebra.singleZeroRingHom : A →+* AddMonoidAlgebra A H) *
        diagonal (fun s ↦ AddMonoidAlgebra.single s 1) := by
  ext1 i j
  rw [mul_diagonal, diagonal_mul, map_apply, map_apply, single_mul_singleZero_mul_single, of_apply,
    map_sum]
  refine Eq.trans ?_ (map_sum (AddMonoidAlgebra.singleAddHom (j - i)) _ _).symm
  refine sum_congr rfl fun b hb ↦ ?_
  rw [map_prod, prod_congr rfl fun e _ ↦ hφX e, AddMonoidAlgebra.prod_single, (mem_filter.1 hb).2]
  rfl

/-- The grading substitution multiplies the generator like the conjugator. -/
private lemma map_log_generator_convolution {N : ℕ} {π : MvPolynomial E R →+* A}
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) {d : H → Rˣ} {S : Matrix H H A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π) {φ : A →+* AddMonoidAlgebra A H}
    (hφS : ∀ s s', φ (S s s') = AddMonoidAlgebra.single (s' - s) (S s s'))
    (hφC : ∀ r : R, φ (π (C r)) = AddMonoidAlgebra.single 0 (π (C r)))
    (hφX : ∀ e, φ (π (X e)) = AddMonoidAlgebra.single (δ e) (π (X e))) (s s' : H) :
    φ (IsNilpotent.log (diagonal (fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R))) *
        (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
          of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)) *
          IsNilpotent.exp (-S))) s s') =
      AddMonoidAlgebra.single (s' - s) (IsNilpotent.log
        (diagonal (fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R))) *
          (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
            of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)) *
            IsNilpotent.exp (-S))) s s') := by
  classical
  set I : Ideal A := (idealOfVars E R).map π with hIdef
  have hI : I ^ (N + 1) = ⊥ := Ideal.map_pow_eq_bot_of_le_ker π hker.ge
  set ψ : A →+* AddMonoidAlgebra A H := AddMonoidAlgebra.singleZeroRingHom with hψ
  set M : Matrix H H A :=
    of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e) with hMdef
  set D : Matrix H H A := diagonal fun s ↦ π (C (d s : R)) with hD
  set D' : Matrix H H A := diagonal fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R)) with hD'
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  have hM1 : ∀ i j, (M - 1) i j ∈ I := convolution_sub_one_mem δ (fun e ↦ π (X e))
    fun e ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)
  have hU : IsNilpotent (D' * (IsNilpotent.exp S * (D * M) * IsNilpotent.exp (-S)) - 1) :=
    isNilpotent_diagonal_inv_mul_exp_conj_sub_one
    (d := fun s ↦ Units.map (π.comp C).toMonoidHom (d s)) hI hM1 hS
  -- the diagonal matrices of the values of the character
  set U : Matrix H H (AddMonoidAlgebra A H) :=
    diagonal fun s ↦ AddMonoidAlgebra.single (-s) 1 with hUdef
  set V : Matrix H H (AddMonoidAlgebra A H) :=
    diagonal fun s ↦ AddMonoidAlgebra.single s 1 with hVdef
  have hconj (X : Matrix H H A) (i j : H) :
      (U * X.map ψ * V) i j = AddMonoidAlgebra.single (j - i) (X i j) := by
    rw [hUdef, hVdef, mul_diagonal, diagonal_mul, map_apply]
    exact single_mul_singleZero_mul_single _ _ _
  have hUV : U * V = 1 := diagonal_single_neg_mul_diagonal_single
  have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
  have hdiag (e : H → A) : U * (diagonal e).map ψ * V = (diagonal e).map ψ := by
    rw [diagonal_map (map_zero ψ), hUdef, (commute_diagonal _ _).eq, Matrix.mul_assoc,
      ← hUdef, hUV, Matrix.mul_one]
  have hDφ (r : H → R) : (diagonal fun s ↦ π (C (r s))).map φ =
      (diagonal fun s ↦ π (C (r s))).map ψ := by
    rw [diagonal_map (map_zero φ), diagonal_map (map_zero ψ)]
    exact congrArg diagonal (funext fun s ↦ hφC (r s))
  have hSφ : S.map φ = U * S.map ψ * V := by
    ext1 i j
    rw [hconj, map_apply, hφS]
  have hMφ : M.map φ = U * M.map ψ * V := map_convolution_grading δ hφX
  have hnψ : IsNilpotent (S.map ψ) := hn.map ψ.mapMatrix
  have hUψ : IsNilpotent (D'.map ψ * (IsNilpotent.exp (S.map ψ) * (D.map ψ * M.map ψ) *
      IsNilpotent.exp (-S.map ψ)) - 1) := by
    have h := hU.map ψ.mapMatrix
    simp only [map_sub, map_mul, map_one, IsNilpotent.map_exp hn, IsNilpotent.map_exp hn.neg,
      map_neg] at h
    exact h
  have hWφ := map_log_normalForm φ D' D M S hn hU
  have hWψ := map_log_normalForm ψ D' D M S hn hU
  rw [hDφ, hDφ, hMφ, hSφ, log_normalForm_diagonal (D'.map ψ) (D.map ψ) (M.map ψ) (S.map ψ) U V
    hUV hVU (hdiag _) (hdiag _) hnψ hUψ, ← hWψ] at hWφ
  have h := congrFun₂ hWφ s s'
  rwa [hconj, map_apply] at h

/-- **Boundary multigrading** (Li, Li, Qi and Sun, Lemma A.3): a monomial of degree at most `N` in
the entry `(s, s')` of the normal form conjugator has bonds whose steps add up to `s' - s`. -/
theorem weight_eq_of_coeff_exp_conj_convolution_ne_zero {N : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    {c : H → κ} {d : H → Rˣ}
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s)) {S : Matrix H H A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', c s = c s' → S s s' = 0)
    (hC : ∀ s s', c s ≠ c s' → (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
      of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)) *
      IsNilpotent.exp (-S)) s s' = 0)
    {s s' : H} {p : MvPolynomial E R} (hp : π p = S s s') {ν : E →₀ ℕ} (hν : ν.degree ≤ N)
    (hcoeff : p.coeff ν ≠ 0) : Finsupp.weight δ ν = s' - s := by
  obtain ⟨φ, hφcoeff, hφC, hφX, hφI⟩ := MvPolynomial.exists_grading_hom δ π hπ hker
  exact MvPolynomial.weight_eq_of_coeff_ne_zero_of_grading δ hker hφcoeff
    (map_grading_exp_conj_convolution δ hker hd hS h0 hC hφC hφX hφI s s') hp hν hcoeff

/-- **Boundary multigrading of the generator** (Li, Li, Qi and Sun, Lemma A.3). -/
theorem weight_eq_of_coeff_generator_convolution_ne_zero {N : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    {c : H → κ} {d : H → Rˣ}
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s)) {S : Matrix H H A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', c s = c s' → S s s' = 0)
    (hC : ∀ s s', c s ≠ c s' → (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
      of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)) *
      IsNilpotent.exp (-S)) s s' = 0)
    {s s' : H} {p : MvPolynomial E R}
    (hp : π p = IsNilpotent.log (diagonal (fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R))) *
      (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
        of fun s s' ↦ ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)) *
        IsNilpotent.exp (-S))) s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : p.coeff ν ≠ 0) :
    Finsupp.weight δ ν = s' - s := by
  obtain ⟨φ, hφcoeff, hφC, hφX, hφI⟩ := MvPolynomial.exists_grading_hom δ π hπ hker
  refine MvPolynomial.weight_eq_of_coeff_ne_zero_of_grading δ hker hφcoeff ?_ hp hν hcoeff
  exact map_log_generator_convolution δ hker hS
    (map_grading_exp_conj_convolution δ hker hd hS h0 hC hφC hφX hφI) hφC hφX s s'

end Matrix
