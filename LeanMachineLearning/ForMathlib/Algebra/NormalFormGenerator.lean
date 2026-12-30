/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.MatrixBlockDiagonalization
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# The generator of the resonant normal form

The generator of the normal form `N = exp S * (diagonal d * M) * exp (-S)` is the logarithm of
`diagonal d⁻¹ * N`, which is unipotent. It is additive over tensor products, and behaves well under
homomorphisms of the coefficients and changes of gauge.

## Main results

* `Matrix.log_kronecker`
* `Matrix.diagonal_inv_mul_exp_conj_sub_one_mem`
* `Matrix.log_normalForm_kronecker`, `Matrix.map_log_normalForm`, `Matrix.log_normalForm_diagonal`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, Lemma A.3, where the generator is `W'`.
-/

public section

open Finset Matrix IsNilpotent
open scoped Kronecker

namespace Matrix

variable {A m n : Type*} [CommRing A] [Algebra ℚ A] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {I : Ideal A} {N : ℕ}

/-- The logarithm of a tensor product of unipotent matrices is the tensor sum of their
logarithms. -/
theorem log_kronecker {U : Matrix m m A} {V : Matrix n n A} (hU : IsNilpotent (U - 1))
    (hV : IsNilpotent (V - 1)) : log (U ⊗ₖ V) = log U ⊗ₖ 1 + 1 ⊗ₖ log V := by
  let f : Matrix m m A →+* Matrix (m × n) (m × n) A :=
    { toFun := fun X ↦ X ⊗ₖ 1
      map_one' := one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← mul_kronecker_mul, one_mul]
      map_zero' := zero_kronecker _
      map_add' := fun X Y ↦ add_kronecker _ _ _ }
  let g : Matrix n n A →+* Matrix (m × n) (m × n) A :=
    { toFun := fun Y ↦ 1 ⊗ₖ Y
      map_one' := one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← mul_kronecker_mul, one_mul]
      map_zero' := kronecker_zero _
      map_add' := fun X Y ↦ kronecker_add _ _ _ }
  have hcomm : Commute (f U) (g V) := by
    change (U ⊗ₖ 1) * (1 ⊗ₖ V) = (1 ⊗ₖ V) * (U ⊗ₖ 1)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  have hprod : f U * g V = U ⊗ₖ V := by
    change (U ⊗ₖ 1) * (1 ⊗ₖ V) = _
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have hfU : IsNilpotent (f U - 1) := by simpa only [map_sub, map_one] using hU.map f
  have hgV : IsNilpotent (g V - 1) := by simpa only [map_sub, map_one] using hV.map g
  rw [← hprod, IsNilpotent.log_mul_of_commute hcomm hfU hgV, ← map_log hU f, ← map_log hV g]
  rfl

/-- The normal form is the diagonal matrix modulo the ideal, so `diagonal d⁻¹` times it is
unipotent. -/
theorem diagonal_inv_mul_exp_conj_sub_one_mem (hI : I ^ (N + 1) = ⊥) {d : n → Aˣ}
    {M S : Matrix n n A} (hM : ∀ i j, (M - 1) i j ∈ I) (hS : ∀ i j, S i j ∈ I) (i j : n) :
    (diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) * (exp S * (diagonal (fun i ↦ (d i : A)) * M) *
      exp (-S)) - 1) i j ∈ I := by
  set π := (Ideal.Quotient.mk I).mapMatrix (m := n) with hπ
  have hzero (X : Matrix n n A) (hX : ∀ i j, X i j ∈ I) : π X = 0 :=
    Matrix.ext fun i j ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hX i j)
  have hn : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  have hexp (X : Matrix n n A) (hX : IsNilpotent X) (h0 : π X = 0) : π (exp X) = 1 := by
    rw [IsNilpotent.map_exp hX π, h0, exp_zero]
  have hM1 : π M = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub]
    exact hzero _ hM
  have hdd : diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) * diagonal (fun i ↦ (d i : A)) = 1 := by
    simp
  have h : π (diagonal (fun i ↦ (((d i)⁻¹ : Aˣ) : A)) *
      (exp S * (diagonal (fun i ↦ (d i : A)) * M) * exp (-S)) - 1) = 0 := by
    rw [map_sub, map_one, map_mul, map_mul, map_mul, map_mul, hexp S hn (hzero S hS),
      hexp (-S) hn.neg (by rw [map_neg, hzero S hS, neg_zero]), hM1, one_mul, mul_one, mul_one,
      ← map_mul, hdd, map_one, sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ h i j)

/-- **The generator commutes with homomorphisms of the coefficients.** -/
theorem map_log_normalForm {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B)
    (d e M S : Matrix n n A) (hS : IsNilpotent S)
    (hU : IsNilpotent (d * (exp S * (e * M) * exp (-S)) - 1)) :
    (log (d * (exp S * (e * M) * exp (-S)))).map φ =
      log (d.map φ * (exp (S.map φ) * (e.map φ * M.map φ) * exp (-S.map φ))) := by
  have h := map_log hU φ.mapMatrix
  rw [RingHom.mapMatrix_apply] at h
  rw [h, map_mul, map_mul, map_mul, map_mul, IsNilpotent.map_exp hS,
    IsNilpotent.map_exp hS.neg, map_neg]
  rfl

/-- **A change of gauge** commuting with the diagonal matrices acts on the generator. -/
theorem log_normalForm_diagonal (d e M S U V : Matrix n n A) (hUV : U * V = 1) (hVU : V * U = 1)
    (hd : U * d * V = d) (he : U * e * V = e) (hS : IsNilpotent S)
    (hW : IsNilpotent (d * (exp S * (e * M) * exp (-S)) - 1)) :
    log (d * (exp (U * S * V) * (e * (U * M * V)) * exp (-(U * S * V)))) =
      U * log (d * (exp S * (e * M) * exp (-S))) * V := by
  let g : Matrix n n A →+* Matrix n n A :=
    { toFun := fun X ↦ U * X * V
      map_one' := by rw [Matrix.mul_one, hUV]
      map_mul' := fun X Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V U, hVU, Matrix.one_mul]
      map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  have hg (X : Matrix n n A) : g X = U * X * V := rfl
  simp only [← hg]
  rw [map_log hW g, map_mul, map_mul, map_mul, map_mul, IsNilpotent.map_exp hS,
    IsNilpotent.map_exp hS.neg, map_neg, hg d, hg e, hd, he]

/-- **The generator of independent systems is the sum of their generators.** -/
theorem log_normalForm_kronecker {S₁ : Matrix m m A} {S₂ : Matrix n n A} (hn₁ : IsNilpotent S₁)
    (hn₂ : IsNilpotent S₂) (e₁ d₁ : m → A) (e₂ d₂ : n → A) (M₁ : Matrix m m A)
    (M₂ : Matrix n n A)
    (hU : IsNilpotent (diagonal e₁ * (exp S₁ * (diagonal d₁ * M₁) * exp (-S₁)) - 1))
    (hV : IsNilpotent (diagonal e₂ * (exp S₂ * (diagonal d₂ * M₂) * exp (-S₂)) - 1)) :
    log (diagonal (fun p : m × n ↦ e₁ p.1 * e₂ p.2) * (exp (S₁ ⊗ₖ 1 + 1 ⊗ₖ S₂) *
        (diagonal (fun p : m × n ↦ d₁ p.1 * d₂ p.2) * (M₁ ⊗ₖ M₂)) *
        exp (-(S₁ ⊗ₖ 1 + 1 ⊗ₖ S₂)))) =
      log (diagonal e₁ * (exp S₁ * (diagonal d₁ * M₁) * exp (-S₁))) ⊗ₖ 1 +
        1 ⊗ₖ log (diagonal e₂ * (exp S₂ * (diagonal d₂ * M₂) * exp (-S₂))) := by
  rw [exp_conj_kronecker_sum hn₁ hn₂, ← diagonal_kronecker_diagonal, ← mul_kronecker_mul,
    log_kronecker hU hV]

end Matrix
