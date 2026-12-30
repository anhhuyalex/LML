/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionBoundaryGrading
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Independent systems of bonds in the normal form of a convolution matrix

If the states are a product and each bond steps in one factor only, the convolution matrix is the
tensor product of those of the two families of bonds. So its normal form conjugator is the tensor
sum of theirs, and with one variable per bond no monomial of it uses bonds of both families.

## Main results

* `Matrix.convolution_sum_eq_kronecker`
* `Matrix.eq_kronecker_of_exp_conj_convolution`
* `Matrix.forall_inl_or_inr_eq_zero_of_coeff_exp_conj_convolution_ne_zero`
* `Matrix.forall_inl_or_inr_eq_zero_of_coeff_generator_convolution_ne_zero`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, Lemma A.3 (connected support). The source
  follows supports through the Baker-Campbell-Hausdorff series; here uniqueness gives them.
-/

public section

open Finset Matrix MvPolynomial
open scoped Kronecker

namespace Matrix

variable {A H₁ H₂ E₁ E₂ κ : Type*} [CommRing A] [AddCommGroup H₁] [AddCommGroup H₂]
  [DecidableEq H₁] [DecidableEq H₂] [Fintype E₁] [Fintype E₂] (δ₁ : E₁ → H₁) (δ₂ : E₂ → H₂)

/-- The steps of two independent families of bonds. -/
local notation "δ₁₂" => Sum.elim (fun e ↦ (δ₁ e, (0 : H₂))) fun e ↦ ((0 : H₁), δ₂ e)
/-- The sum of the weights of the sets of bonds with total step `h`. -/
local notation "Z[" δ ", " w ", " h "]" =>
  ∑ b with ∑ e ∈ b, δ e = h, ∏ e ∈ b, w e

/-- The convolution matrix of two independent families of bonds is a tensor product. -/
theorem convolution_sum_eq_kronecker (w : E₁ ⊕ E₂ → A) :
    (of fun s s' : H₁ × H₂ ↦ Z[δ₁₂, w, s' - s]) =
      (of fun s s' ↦ Z[δ₁, fun e ↦ w (.inl e), s' - s]) ⊗ₖ
        of fun s s' ↦ Z[δ₂, fun e ↦ w (.inr e), s' - s] := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kroneckerMap_apply, of_apply, sum_filter]
  rw [sum_mul_sum, ← Fintype.sum_prod_type',
    ← Equiv.sum_comp (Finset.sumEquiv.symm.toEquiv : Finset E₁ × Finset E₂ ≃ Finset (E₁ ⊕ E₂))]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx : (Finset.sumEquiv.symm.toEquiv x : Finset (E₁ ⊕ E₂)) = x.1.disjSum x.2 := rfl
  rw [hx, sum_disjSum, prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
    Prod.snd_sum, sum_const_zero, add_zero, zero_add, Prod.fst_sub, Prod.snd_sub, ite_and]
  split_ifs <;> simp

variable [Algebra ℚ A] [Fintype H₁] [Fintype H₂] [AddCommGroup κ] {I : Ideal A} {N : ℕ}
  {c₁ : H₁ → κ} {c₂ : H₂ → κ} {d₁ : H₁ → Aˣ} {d₂ : H₂ → Aˣ}

/-- **The normal form of independent systems** is the tensor sum of their normal forms. -/
theorem eq_kronecker_of_exp_conj_convolution (hI : I ^ (N + 1) = ⊥) {w : E₁ ⊕ E₂ → A}
    (hw : ∀ e, w e ∈ I)
    (hd : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 →
      IsUnit ((d₁ q.1 : A) * d₂ q.2 - d₁ p.1 * d₂ p.2))
    {S₁ : Matrix H₁ H₁ A} (hS₁ : ∀ i j, S₁ i j ∈ I) (h0₁ : ∀ i j, c₁ i = c₁ j → S₁ i j = 0)
    (hC₁ : ∀ i j, c₁ i ≠ c₁ j → (IsNilpotent.exp S₁ * (diagonal (fun s ↦ (d₁ s : A)) *
      of fun s s' ↦ Z[δ₁, fun e ↦ w (.inl e), s' - s]) * IsNilpotent.exp (-S₁)) i j = 0)
    {S₂ : Matrix H₂ H₂ A} (hS₂ : ∀ i j, S₂ i j ∈ I) (h0₂ : ∀ i j, c₂ i = c₂ j → S₂ i j = 0)
    (hC₂ : ∀ i j, c₂ i ≠ c₂ j → (IsNilpotent.exp S₂ * (diagonal (fun s ↦ (d₂ s : A)) *
      of fun s s' ↦ Z[δ₂, fun e ↦ w (.inr e), s' - s]) * IsNilpotent.exp (-S₂)) i j = 0)
    {S : Matrix (H₁ × H₂) (H₁ × H₂) A} (hS : ∀ p q, S p q ∈ I)
    (h0 : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 = c₁ q.1 + c₂ q.2 → S p q = 0)
    (hC : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 →
      (IsNilpotent.exp S * (diagonal (fun p : H₁ × H₂ ↦ (d₁ p.1 : A) * d₂ p.2) *
        of fun s s' ↦ Z[δ₁₂, w, s' - s]) * IsNilpotent.exp (-S)) p q = 0) :
    S = S₁ ⊗ₖ 1 + 1 ⊗ₖ S₂ := by
  have hM := convolution_sub_one_mem (Sum.elim (fun e ↦ (δ₁ e, (0 : H₂))) fun e ↦ (0, δ₂ e)) w hw
  have h := exp_conj_charge_kronecker hI hS₁ h0₁ hC₁ hS₂ h0₂ hC₂
  rw [← convolution_sum_eq_kronecker] at h
  refine (existsUnique_exp_conj_charge hI (fun p : H₁ × H₂ ↦ c₁ p.1 + c₂ p.2)
    (fun p ↦ d₁ p.1 * d₂ p.2) (fun p q hpq ↦ ?_) hM).unique ⟨hS, h0, ?_⟩ ?_
  · simpa only [Units.val_mul] using hd p q hpq
  · simpa only [Units.val_mul] using hC
  · simpa only [Units.val_mul] using h

variable {R σ τ H : Type*} [CommRing R] [AddCommGroup H] [DecidableEq H] [Fintype H] [Fintype τ]

/-- The substitution which sets the variables outside a subfamily to zero. -/
private lemma exists_setZero_hom {R σ τ : Type*} [CommRing R] {f : τ → σ}
    (hf : Function.Injective f) :
    ∃ ρ : MvPolynomial σ R →+* MvPolynomial σ R,
      (∀ g, ρ g = rename f (killCompl hf g)) ∧ (∀ t, ρ (X (f t)) = X (f t)) ∧
      (∀ r, ρ (C r) = C r) ∧ (idealOfVars σ R).map ρ ≤ idealOfVars σ R := by
  set ρ : MvPolynomial σ R →+* MvPolynomial σ R :=
    ((rename f).comp (killCompl hf)).toRingHom with hρ
  have hρX (t : τ) : ρ (X (f t)) = X (f t) := by
    change rename f (killCompl hf (X (f t))) = _
    rw [← rename_X (R := R) f t, killCompl_rename_app]
  refine ⟨ρ, fun g ↦ rfl, hρX, fun r ↦ ((rename f).comp (killCompl hf)).commutes r, ?_⟩
  refine (Ideal.map_span ρ _).le.trans (Ideal.span_le.2 ?_)
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  by_cases hv : v ∈ Set.range f
  · obtain ⟨t, rfl⟩ := hv
    rw [hρX]
    exact Ideal.subset_span ⟨f t, rfl⟩
  · have h : ρ (X v) = 0 := by
      change rename f (killCompl hf (X v)) = 0
      rw [killCompl, aeval_X, dite_eq_right hv, map_zero]
    rw [h]
    exact zero_mem _

omit [AddCommGroup κ] in
/-- The conjugator of the bonds of a subfamily is represented by polynomials in their variables. -/
private lemma exists_rename_conjugator (π : MvPolynomial σ R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars σ R ^ (N + 1)) {f : τ → σ} (hf : Function.Injective f)
    (δ : τ → H) {c : H → κ} {d : H → Rˣ}
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s)) :
    ∃ S : Matrix H H A, (∀ i j, S i j ∈ (idealOfVars σ R).map π) ∧
      (∀ i j, c i = c j → S i j = 0) ∧
      (∀ i j, c i ≠ c j → (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
        of fun s s' ↦ Z[δ, fun e ↦ π (X (f e)), s' - s]) * IsNilpotent.exp (-S)) i j = 0) ∧
      (∀ i j, ∃ g : MvPolynomial τ R, π (rename f g) = S i j) ∧
      ∀ i j, ∃ g : MvPolynomial τ R, π (rename f g) =
        IsNilpotent.log (diagonal (fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R))) *
          (IsNilpotent.exp S * (diagonal (fun s ↦ π (C (d s : R))) *
            of fun s s' ↦ Z[δ, fun e ↦ π (X (f e)), s' - s]) * IsNilpotent.exp (-S))) i j := by
  set I : Ideal A := (idealOfVars σ R).map π with hIdef
  have hI : I ^ (N + 1) = ⊥ := Ideal.map_pow_eq_bot_of_le_ker π hker.ge
  have hw (e : τ) : π (X (f e)) ∈ I := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨f e, rfl⟩)
  set dA : H → Aˣ := fun s ↦ Units.map (π.comp C).toMonoidHom (d s) with hdA
  have hd' (a b : H) (h : c a ≠ c b) : IsUnit ((dA b : A) - dA a) := by
    change IsUnit (π (C (d b : R)) - π (C (d a : R)))
    rw [← map_sub, ← map_sub]
    exact ((hd a b h).map C).map π
  obtain ⟨S, ⟨hS, h0, hC⟩, huniq⟩ :=
    existsUnique_exp_conj_convolution δ (fun e ↦ π (X (f e))) (c := c) (d := dA) hI hw hd'
  refine ⟨S, hS, h0, hC, ?_⟩
  obtain ⟨ρ, hρ, hρX, hρC, hρI⟩ := exists_setZero_hom (R := R) hf
  have hk : RingHom.ker π ≤ RingHom.ker (π.comp ρ) := fun a ha ↦ by
    have h := (Ideal.map_pow ρ _ (N + 1)).le (Ideal.mem_map_of_mem ρ (hker ▸ ha))
    have h' := Ideal.pow_right_mono hρI (N + 1) h
    rwa [← hker] at h'
  set φ : A →+* A := RingHom.liftOfSurjective π hπ ⟨π.comp ρ, hk⟩ with hφ
  have hlift (a) : φ (π a) = π (ρ a) := RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hφI : ∀ a ∈ I, φ a ∈ I := fun a ha ↦ by
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 ha
    rw [hlift]
    exact Ideal.mem_map_of_mem _ (hρI (Ideal.mem_map_of_mem ρ hb))
  have h := exp_conj_charge_map hI hS h0 hC φ hφI
  have hφd : φ ∘ (fun s ↦ (dA s : A)) = fun s ↦ (dA s : A) := by
    funext s
    change φ (π (C (d s : R))) = π (C (d s : R))
    rw [hlift, hρC]
  have hφM : (of fun s s' ↦ Z[δ, fun e ↦ π (X (f e)), s' - s]).map φ =
      of fun s s' ↦ Z[δ, fun e ↦ π (X (f e)), s' - s] := by
    ext s s'
    simp only [map_apply, of_apply, map_sum, map_prod, hlift, hρX]
  rw [hφd, hφM] at h
  have hfix := huniq _ h
  have hrep (a : A) (ha : φ a = a) : ∃ g : MvPolynomial τ R, π (rename f g) = a := by
    obtain ⟨g, hg⟩ := hπ a
    refine ⟨killCompl hf g, ?_⟩
    rw [← hρ, ← hlift, hg, ha]
  refine ⟨fun i j ↦ hrep _ (congrFun₂ hfix i j), fun i j ↦ hrep _ ?_⟩
  set D : Matrix H H A := diagonal fun s ↦ π (C (d s : R)) with hD
  set D' : Matrix H H A := diagonal fun s ↦ π (C (((d s)⁻¹ : Rˣ) : R)) with hD'
  have hDφ (r : H → R) : (diagonal fun s ↦ π (C (r s))).map φ = diagonal fun s ↦ π (C (r s)) := by
    rw [diagonal_map (map_zero φ)]
    exact congrArg diagonal (funext fun s ↦ by simp only [hlift, hρC])
  have hU := isNilpotent_of_forall_mem hI fun i j ↦ diagonal_inv_mul_exp_conj_sub_one_mem
    (d := dA) hI (convolution_sub_one_mem δ (fun e ↦ π (X (f e))) hw) hS i j
  have hW := map_log_normalForm φ D' D (of fun s s' ↦ Z[δ, fun e ↦ π (X (f e)), s' - s]) S
    (isNilpotent_of_forall_mem hI hS) hU
  rw [hDφ, hDφ, hφM, hfix] at hW
  exact congrFun₂ hW i j

omit [Algebra ℚ A] [Fintype E₁] [Fintype E₂] in
/-- A sum of an element in the variables of one family and one in those of the other has no mixed
monomial. -/
private lemma forall_inl_or_inr_eq_zero_of_eq {π : MvPolynomial (E₁ ⊕ E₂) R →+* A}
    (hker : RingHom.ker π = idealOfVars (E₁ ⊕ E₂) R ^ (N + 1)) {x : MvPolynomial E₁ R}
    {y : MvPolynomial E₂ R} {a b : R} {f : MvPolynomial (E₁ ⊕ E₂) R}
    (hf : π f = π (rename Sum.inl x) * π (C a) + π (C b) * π (rename Sum.inr y))
    {ν : E₁ ⊕ E₂ →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : f.coeff ν ≠ 0) :
    (∀ e, ν (.inr e) = 0) ∨ ∀ e, ν (.inl e) = 0 := by
  set F : MvPolynomial (E₁ ⊕ E₂) R := rename Sum.inl x * C a + C b * rename Sum.inr y with hF
  have hfF : f - F ∈ idealOfVars (E₁ ⊕ E₂) R ^ (N + 1) := by
    rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero, hf, hF, map_add, map_mul, map_mul]
  have hcf : f.coeff ν = F.coeff ν := by
    have h := (mem_pow_idealOfVars_iff' _ _).1 hfF ν (by omega)
    rwa [AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero] at h
  by_contra hmix
  simp only [not_or, not_forall] at hmix
  obtain ⟨⟨e₂, he₂⟩, e₁, he₁⟩ := hmix
  have h1 : (rename Sum.inl x : MvPolynomial (E₁ ⊕ E₂) R).coeff ν = 0 :=
    coeff_rename_eq_zero _ _ _ fun u hu ↦ absurd (hu ▸ he₂ : Finsupp.mapDomain Sum.inl u
      (.inr e₂) ≠ 0) (not_not.2 (Finsupp.mapDomain_of_notMem_range _ _ (by simp)))
  have h2 : (rename Sum.inr y : MvPolynomial (E₁ ⊕ E₂) R).coeff ν = 0 :=
    coeff_rename_eq_zero _ _ _ fun u hu ↦ absurd (hu ▸ he₁ : Finsupp.mapDomain Sum.inr u
      (.inl e₁) ≠ 0) (not_not.2 (Finsupp.mapDomain_of_notMem_range _ _ (by simp)))
  apply hcoeff
  rw [hcf, hF, AddMonoidAlgebra.coeff_add, add_apply, mul_comm, coeff_C_mul, coeff_C_mul,
    h1, h2, mul_zero, mul_zero, add_zero]

omit [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂] in
/-- Unit differences of the products give unit differences of each factor. -/
private lemma isUnit_sub_factors {c₁ : H₁ → κ} {c₂ : H₂ → κ}
    {d₁ : H₁ → Rˣ} {d₂ : H₂ → Rˣ}
    (hd : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 →
      IsUnit ((d₁ q.1 : R) * d₂ q.2 - d₁ p.1 * d₂ p.2)) :
    (∀ a a', c₁ a ≠ c₁ a' → IsUnit ((d₁ a' : R) - d₁ a)) ∧
      ∀ b b', c₂ b ≠ c₂ b' → IsUnit ((d₂ b' : R) - d₂ b) := by
  refine ⟨fun a a' h ↦ ?_, fun b b' h ↦ ?_⟩
  · have h' := hd (a, 0) (a', 0) (by simpa using h)
    rw [← sub_mul] at h'
    exact isUnit_of_mul_isUnit_left h'
  · have h' := hd (0, b) (0, b') (by simpa using h)
    rw [← mul_sub] at h'
    exact isUnit_of_mul_isUnit_right h'

/-- **Connected support** (Li, Li, Qi and Sun, Lemma A.3): no monomial of degree at most `N` of the
normal form conjugator of two independent systems uses bonds of both. -/
theorem forall_inl_or_inr_eq_zero_of_coeff_exp_conj_convolution_ne_zero
    (π : MvPolynomial (E₁ ⊕ E₂) R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars (E₁ ⊕ E₂) R ^ (N + 1)) {d₁ : H₁ → Rˣ} {d₂ : H₂ → Rˣ}
    (hd : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 →
      IsUnit ((d₁ q.1 : R) * d₂ q.2 - d₁ p.1 * d₂ p.2))
    {S : Matrix (H₁ × H₂) (H₁ × H₂) A} (hS : ∀ p q, S p q ∈ (idealOfVars (E₁ ⊕ E₂) R).map π)
    (h0 : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 = c₁ q.1 + c₂ q.2 → S p q = 0)
    (hC : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 → (IsNilpotent.exp S *
      (diagonal (fun p : H₁ × H₂ ↦ π (C (d₁ p.1 : R)) * π (C (d₂ p.2 : R))) *
        of fun s s' ↦ Z[δ₁₂, fun e ↦ π (X e), s' - s]) * IsNilpotent.exp (-S)) p q = 0)
    {p q : H₁ × H₂} {f : MvPolynomial (E₁ ⊕ E₂) R} (hf : π f = S p q) {ν : E₁ ⊕ E₂ →₀ ℕ}
    (hν : ν.degree ≤ N) (hcoeff : f.coeff ν ≠ 0) :
    (∀ e, ν (.inr e) = 0) ∨ ∀ e, ν (.inl e) = 0 := by
  obtain ⟨hd₁, hd₂⟩ := isUnit_sub_factors hd
  obtain ⟨S₁, hS₁, h0₁, hC₁, g₁, -⟩ := exists_rename_conjugator π hπ hker
    (Sum.inl_injective (β := E₂)) δ₁ hd₁
  obtain ⟨S₂, hS₂, h0₂, hC₂, g₂, -⟩ := exists_rename_conjugator π hπ hker
    (Sum.inr_injective (α := E₁)) δ₂ hd₂
  have hI : (idealOfVars (E₁ ⊕ E₂) R).map π ^ (N + 1) = ⊥ :=
    Ideal.map_pow_eq_bot_of_le_ker π hker.ge
  have h := eq_kronecker_of_exp_conj_convolution δ₁ δ₂ hI (w := fun e ↦ π (X e))
    (fun e ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)) (c₁ := c₁) (c₂ := c₂)
    (d₁ := fun s ↦ Units.map (π.comp C).toMonoidHom (d₁ s))
    (d₂ := fun s ↦ Units.map (π.comp C).toMonoidHom (d₂ s)) (fun p q hpq ↦ by
      change IsUnit (π (C (d₁ q.1 : R)) * π (C (d₂ q.2 : R)) -
        π (C (d₁ p.1 : R)) * π (C (d₂ p.2 : R)))
      simpa only [map_sub, map_mul] using ((hd p q hpq).map C).map π)
    hS₁ h0₁ hC₁ hS₂ h0₂ hC₂ hS h0 hC
  obtain ⟨x, hx⟩ := g₁ p.1 q.1
  obtain ⟨y, hy⟩ := g₂ p.2 q.2
  refine forall_inl_or_inr_eq_zero_of_eq hker (x := x) (y := y)
    (a := if p.2 = q.2 then 1 else 0) (b := if p.1 = q.1 then 1 else 0) ?_ hν hcoeff
  rw [hf, h, hx, hy, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply, Matrix.one_apply,
    Matrix.one_apply]
  simp only [apply_ite C, apply_ite π, map_one, map_zero]

/-- **Connected support of the generator** (Li, Li, Qi and Sun, Lemma A.3): no monomial of degree
at most `N` of the generator of two independent systems uses bonds of both. -/
theorem forall_inl_or_inr_eq_zero_of_coeff_generator_convolution_ne_zero
    (π : MvPolynomial (E₁ ⊕ E₂) R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars (E₁ ⊕ E₂) R ^ (N + 1)) {d₁ : H₁ → Rˣ} {d₂ : H₂ → Rˣ}
    (hd : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 →
      IsUnit ((d₁ q.1 : R) * d₂ q.2 - d₁ p.1 * d₂ p.2))
    {S : Matrix (H₁ × H₂) (H₁ × H₂) A} (hS : ∀ p q, S p q ∈ (idealOfVars (E₁ ⊕ E₂) R).map π)
    (h0 : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 = c₁ q.1 + c₂ q.2 → S p q = 0)
    (hC : ∀ p q : H₁ × H₂, c₁ p.1 + c₂ p.2 ≠ c₁ q.1 + c₂ q.2 → (IsNilpotent.exp S *
      (diagonal (fun p : H₁ × H₂ ↦ π (C (d₁ p.1 : R)) * π (C (d₂ p.2 : R))) *
        of fun s s' ↦ Z[δ₁₂, fun e ↦ π (X e), s' - s]) * IsNilpotent.exp (-S)) p q = 0)
    {p q : H₁ × H₂} {f : MvPolynomial (E₁ ⊕ E₂) R}
    (hf : π f = IsNilpotent.log (diagonal (fun p : H₁ × H₂ ↦
        π (C (((d₁ p.1)⁻¹ : Rˣ) : R)) * π (C (((d₂ p.2)⁻¹ : Rˣ) : R))) *
      (IsNilpotent.exp S * (diagonal (fun p : H₁ × H₂ ↦
          π (C (d₁ p.1 : R)) * π (C (d₂ p.2 : R))) *
        of fun s s' ↦ Z[δ₁₂, fun e ↦ π (X e), s' - s]) * IsNilpotent.exp (-S))) p q)
    {ν : E₁ ⊕ E₂ →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : f.coeff ν ≠ 0) :
    (∀ e, ν (.inr e) = 0) ∨ ∀ e, ν (.inl e) = 0 := by
  obtain ⟨hd₁, hd₂⟩ := isUnit_sub_factors hd
  obtain ⟨S₁, hS₁, h0₁, hC₁, -, g₁⟩ := exists_rename_conjugator π hπ hker
    (Sum.inl_injective (β := E₂)) δ₁ hd₁
  obtain ⟨S₂, hS₂, h0₂, hC₂, -, g₂⟩ := exists_rename_conjugator π hπ hker
    (Sum.inr_injective (α := E₁)) δ₂ hd₂
  have hI : (idealOfVars (E₁ ⊕ E₂) R).map π ^ (N + 1) = ⊥ :=
    Ideal.map_pow_eq_bot_of_le_ker π hker.ge
  have hw (e : E₁ ⊕ E₂) : π (X e) ∈ (idealOfVars (E₁ ⊕ E₂) R).map π :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)
  have h := eq_kronecker_of_exp_conj_convolution δ₁ δ₂ hI hw (c₁ := c₁) (c₂ := c₂)
    (d₁ := fun s ↦ Units.map (π.comp C).toMonoidHom (d₁ s))
    (d₂ := fun s ↦ Units.map (π.comp C).toMonoidHom (d₂ s)) (fun p q hpq ↦ by
      change IsUnit (π (C (d₁ q.1 : R)) * π (C (d₂ q.2 : R)) -
        π (C (d₁ p.1 : R)) * π (C (d₂ p.2 : R)))
      simpa only [map_sub, map_mul] using ((hd p q hpq).map C).map π)
    hS₁ h0₁ hC₁ hS₂ h0₂ hC₂ hS h0 hC
  obtain ⟨x, hx⟩ := g₁ p.1 q.1
  obtain ⟨y, hy⟩ := g₂ p.2 q.2
  have hU₁ := isNilpotent_of_forall_mem hI fun i j ↦ diagonal_inv_mul_exp_conj_sub_one_mem
    (d := fun s ↦ Units.map (π.comp C).toMonoidHom (d₁ s)) hI
    (convolution_sub_one_mem δ₁ _ fun e ↦ hw (.inl e)) hS₁ i j
  have hU₂ := isNilpotent_of_forall_mem hI fun i j ↦ diagonal_inv_mul_exp_conj_sub_one_mem
    (d := fun s ↦ Units.map (π.comp C).toMonoidHom (d₂ s)) hI
    (convolution_sub_one_mem δ₂ _ fun e ↦ hw (.inr e)) hS₂ i j
  have hW := log_normalForm_kronecker (isNilpotent_of_forall_mem hI hS₁)
    (isNilpotent_of_forall_mem hI hS₂) _ _ _ _ _ _ hU₁ hU₂
  have hM := convolution_sum_eq_kronecker δ₁ δ₂ (fun e : E₁ ⊕ E₂ ↦ π (X e))
  beta_reduce at hM hW
  rw [← h, ← hM] at hW
  refine forall_inl_or_inr_eq_zero_of_eq hker (x := x) (y := y)
    (a := if p.2 = q.2 then 1 else 0) (b := if p.1 = q.1 then 1 else 0) ?_ hν hcoeff
  rw [hf, hx, hy]
  refine (congrFun₂ hW p q).trans ?_
  rw [Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [apply_ite C, apply_ite π, map_one, map_zero]
  rfl

end Matrix
