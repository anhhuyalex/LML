/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The matrix equation `L * L - a • L = C`

This is the Riccati equation `1 - L⁻¹ C L⁻¹ - a L⁻¹ = 0` satisfied by the mode of a matrix
generalized inverse Gaussian density.

## Main results

* `Matrix.one_sub_inv_mul_mul_inv_sub_smul_inv_eq_zero_iff`: the two forms of the equation.
* `Matrix.PosDef.existsUnique_posDef_mul_self_sub_smul_eq`: for positive definite `C` and any real
  `a` there is exactly one positive definite solution, `a / 2 + √(C + a² / 4)`.
* `Matrix.mul_inv_mul_sq_add_smul_eq`: if `C = C' B` then `T = B L⁻¹ C'` solves
  `T * T + a • T = B C'`.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equation (10.42). The thesis cites Butler and Wood (2003)
  for the commutation of the solutions with `C`; it is immediate from the second form.
-/

public section

open scoped Matrix MatrixOrder

namespace Matrix

section CommRing

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n] [CommRing R] {L : Matrix n n R}

/-- The stationarity equation `1 - L⁻¹ C L⁻¹ - a L⁻¹ = 0` is the quadratic equation
`L * L - a • L = C`. -/
theorem one_sub_inv_mul_mul_inv_sub_smul_inv_eq_zero_iff (hL : IsUnit L.det) (C : Matrix n n R)
    (a : R) : 1 - L⁻¹ * C * L⁻¹ - a • L⁻¹ = 0 ↔ L * L - a • L = C := by
  have h1 : L * (1 - L⁻¹ * C * L⁻¹ - a • L⁻¹) * L = L * L - a • L - C := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      mul_nonsing_inv _ hL, Matrix.one_mul, ← Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_right _ _ hL]
    abel
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Matrix.mul_zero, Matrix.zero_mul] at h1
    exact sub_eq_zero.1 h1.symm
  · rw [h, sub_self] at h1
    have h2 := congrArg (fun M => L⁻¹ * M * L⁻¹) h1
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hL, Matrix.one_mul,
      mul_nonsing_inv_cancel_right _ _ hL] at h2

/-- **Push-through for the quadratic equation**: if `L * L - a • L = C' * B` then
`T = B * L⁻¹ * C'` satisfies `T * T + a • T = B * C'`. -/
theorem mul_inv_mul_sq_add_smul_eq (hL : IsUnit L.det) {a : R} (B : Matrix m n R)
    (C' : Matrix n m R) (h : L * L - a • L = C' * B) :
    (B * L⁻¹ * C') * (B * L⁻¹ * C') + a • (B * L⁻¹ * C') = B * C' := by
  have key : L⁻¹ * (C' * B) * L⁻¹ = 1 - a • L⁻¹ := by
    rw [← h, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
    rw [nonsing_inv_mul _ hL, Matrix.one_mul, mul_nonsing_inv _ hL]
    rw [Matrix.mul_smul, nonsing_inv_mul _ hL, Matrix.smul_mul, Matrix.one_mul]
  have e : (B * L⁻¹ * C') * (B * L⁻¹ * C') = B * (L⁻¹ * (C' * B) * L⁻¹) * C' := by
    simp only [Matrix.mul_assoc]
  rw [e, key, Matrix.mul_sub, Matrix.sub_mul]
  rw [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, sub_add_cancel]

end CommRing

variable {n : Type*} [Fintype n] [DecidableEq n] {L C : Matrix n n ℝ} {a : ℝ}

omit [DecidableEq n] in
/-- An eigenvalue `t` of a solution satisfies `0 < t (t - a)` when the right side is positive
definite. -/
private lemma mul_sub_pos_of_eigenvector (hC : C.PosDef) (h : L * L - a • L = C) {v : n → ℝ}
    (hv : v ≠ 0) {t : ℝ} (ht : L *ᵥ v = t • v) : 0 < t * (t - a) := by
  have e : C *ᵥ v = (t * (t - a)) • v := by
    rw [← h, sub_mulVec, smul_mulVec, ← mulVec_mulVec]
    rw [ht, mulVec_smul, ht, smul_smul]
    rw [smul_smul, ← sub_smul]
    ring_nf
  have h1 := hC.dotProduct_mulVec_pos hv
  rw [star_trivial, e, dotProduct_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- A symmetric solution is positive definite exactly when it lies above `a / 2`. -/
private lemma posDef_iff_posSemidef_sub (hC : C.PosDef) (h : L * L - a • L = C)
    (hL : L.IsHermitian) : L.PosDef ↔ (L - (a / 2) • 1).PosSemidef := by
  have hM : (L - (a / 2) • 1).IsHermitian :=
    hL.sub (isHermitian_one.smul (IsSelfAdjoint.all _))
  constructor
  · intro hp
    refine hM.posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
    set v := ⇑(hM.eigenvectorBasis i) with hv
    have hv0 : v ≠ 0 := fun h0 => hM.eigenvectorBasis.orthonormal.ne_zero i
      (by ext j; exact congrFun h0 j)
    set μ := hM.eigenvalues i with hμ
    have ht : L *ᵥ v = (μ + a / 2) • v := by
      have := hM.mulVec_eigenvectorBasis i
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at this
      rw [add_smul]
      exact this
    have h1 := mul_sub_pos_of_eigenvector hC h hv0 ht
    have h2 : 0 < (μ + a / 2) * (v ⬝ᵥ v) := by
      have := hp.dotProduct_mulVec_pos hv0
      rwa [star_trivial, ht, dotProduct_smul, smul_eq_mul] at this
    have h3 : 0 < μ + a / 2 :=
      pos_of_mul_pos_left h2 (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    change 0 ≤ μ
    nlinarith [pos_of_mul_pos_right h1 h3.le]
  · intro hp
    refine hL.posDef_iff_eigenvalues_pos.2 fun i => ?_
    set v := ⇑(hL.eigenvectorBasis i) with hv
    have hv0 : v ≠ 0 := fun h0 => hL.eigenvectorBasis.orthonormal.ne_zero i
      (by ext j; exact congrFun h0 j)
    set t := hL.eigenvalues i with htdef
    have ht : L *ᵥ v = t • v := hL.mulVec_eigenvectorBasis i
    have h1 := mul_sub_pos_of_eigenvector hC h hv0 ht
    have h2 : 0 ≤ (t - a / 2) * (v ⬝ᵥ v) := by
      have := hp.dotProduct_mulVec_nonneg v
      rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, ht, ← sub_smul, dotProduct_smul,
        smul_eq_mul] at this
    have hvv : 0 < v ⬝ᵥ v := by
      simpa using (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hv0
    have h3 : 0 ≤ t - a / 2 := nonneg_of_mul_nonneg_left h2 hvv
    change 0 < t
    by_contra h4
    nlinarith [not_lt.1 h4]

omit [DecidableEq n] in
/-- **The quadratic matrix equation has exactly one positive definite solution**,
`a / 2 + √(C + a² / 4)`. -/
theorem PosDef.existsUnique_posDef_mul_self_sub_smul_eq (hC : C.PosDef) (a : ℝ) :
    ∃! L : Matrix n n ℝ, L.PosDef ∧ L * L - a • L = C := by
  classical
  set D := C + (a ^ 2 / 4) • (1 : Matrix n n ℝ) with hD
  have hD0 : 0 ≤ D := nonneg_iff_posSemidef.2
    (hC.posSemidef.add (PosSemidef.one.smul (by positivity)))
  have hsq (M : Matrix n n ℝ) : (M + (a / 2) • 1) * (M + (a / 2) • 1) -
      a • (M + (a / 2) • 1) = M * M - (a ^ 2 / 4) • 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module
  set s := CFC.sqrt D with hs
  have hs0 : s.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg D)
  have hsol : (s + (a / 2) • 1) * (s + (a / 2) • 1) - a • (s + (a / 2) • 1) = C := by
    rw [hsq, hs, CFC.sqrt_mul_sqrt_self D hD0]
    rw [hD, add_sub_cancel_right]
  refine ⟨s + (a / 2) • 1, ⟨?_, hsol⟩, fun L ⟨hL, h⟩ => ?_⟩
  · refine (posDef_iff_posSemidef_sub hC hsol
      (hs0.isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all _)))).2 ?_
    rwa [add_sub_cancel_right]
  · have hM := (posDef_iff_posSemidef_sub hC h hL.isHermitian).1 hL
    have e : (L - (a / 2) • 1) * (L - (a / 2) • 1) = D := by
      have h1 := hsq (L - (a / 2) • 1)
      rw [sub_add_cancel, h] at h1
      rw [hD, h1, sub_add_cancel]
    have := CFC.sqrt_unique e (nonneg_iff_posSemidef.2 hM)
    rw [hs, this, sub_add_cancel]

end Matrix
