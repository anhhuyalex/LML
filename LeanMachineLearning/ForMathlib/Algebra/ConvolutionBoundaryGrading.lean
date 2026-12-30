/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionBlockDiagonalization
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
* `Ideal.map_pow_eq_bot_of_le_ker`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, Lemma A.3 (boundary multigrading).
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
private lemma exists_grading_hom {N : ℕ} (π : MvPolynomial E R →+* A)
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

namespace Matrix

variable {κ : Type*} [Algebra ℚ A] [DecidableEq H] [Fintype H] [Fintype E]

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
  classical
  obtain ⟨φ, hφcoeff, hφC, hφX, hφI⟩ := exists_grading_hom δ π hπ hker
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
  have hgr : φ (S s s') = χ (s' - s) * ψ (S s s') := by
    refine map_exp_conj_convolution (A := A) δ (fun e ↦ π (X e))
      (d := fun s ↦ Units.map (π.comp C).toMonoidHom (d s)) (c := c) hI hJ hX
      (fun a b h ↦ ?_) hS h0 hC φ ψ hφI (fun a ha ↦ Ideal.mem_map_of_mem _ ha)
      (fun a ↦ hφC _) χ (fun e ↦ (hφX e).trans (hsingle _ _)) s s'
    change IsUnit (π (C (d b : R)) - π (C (d a : R)))
    rw [← map_sub, ← map_sub]
    exact ((hd a b h).map C).map π
  by_contra hne
  have h := congrArg (fun x : AddMonoidAlgebra A H ↦ x.coeff (Finsupp.weight δ ν)) hgr
  simp only [← hsingle, AddMonoidAlgebra.coeff_single] at h
  rw [← hp, hφcoeff, Finsupp.single_eq_of_ne hne, ← RingHom.mem_ker, hker,
    mem_pow_idealOfVars_iff] at h
  refine absurd (h ν ?_) (by omega)
  rw [mem_support_iff, coeff_weightedHomogeneousComponent, ite_eq_left rfl]
  exact hcoeff

end Matrix
