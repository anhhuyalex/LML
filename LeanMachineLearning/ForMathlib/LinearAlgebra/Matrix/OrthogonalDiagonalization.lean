/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Orthogonal conjugation and the diagonalization of a PSD weight

Facts about orthogonal change of basis (`Uᵀ U = 1`), stated for arbitrary finite index types:

* `Matrix.IsHermitian.exists_orthogonal_mul_diagonal` and the determinant, inverse, shift and
  quadratic form of `U diag(d) Uᵀ`;
* `Matrix.inv_transpose_mul_mul_orthogonal`: `(Uᵀ M U)⁻¹ = Uᵀ M⁻¹ U` for every `M` (with the
  convention `0⁻¹ = 0` for singular `M`);
* `Matrix.exists_trace_mul_eq_sum_eigenvalues`: for a positive semidefinite `C` there are an
  orthogonal `U` and nonnegative weights `w` with `∑ w = tr C` and
  `tr (C N) = ∑ⱼ wⱼ (Uᵀ N U)ⱼⱼ` for every `N`. This reduces a trace against a PSD weight to a
  nonnegatively weighted sum of diagonal entries after a rotation.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-- The inverse of an orthogonal conjugate: `(Uᵀ M U)⁻¹ = Uᵀ M⁻¹ U` for `Uᵀ U = 1`. -/
theorem inv_transpose_mul_mul_orthogonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M U : Matrix ι ι R) (hU : Uᵀ * U = 1) : (Uᵀ * M * U)⁻¹ = Uᵀ * M⁻¹ * U := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have h1 : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hU'
  have h2 : (Uᵀ)⁻¹ = U := Matrix.inv_eq_right_inv hU
  simp only [Matrix.mul_inv_rev, h1, h2, Matrix.mul_assoc]

/-- **A Hermitian real matrix in diagonal form**: `C = U diag(w) Uᵀ` with `U` orthogonal and `w`
the eigenvalues. -/
theorem IsHermitian.exists_orthogonal_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ C = U * diagonal hC.eigenvalues * Uᵀ := by
  set U : Matrix ι ι ℝ := (hC.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have h1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hC.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  refine ⟨U, h1, mul_eq_one_comm.1 h1, ?_⟩
  conv_lhs => rw [hC.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hU]

section OrthogonalDiagonal

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {U : Matrix ι ι R}

/-- The determinant of an orthogonal conjugate of a diagonal matrix. -/
theorem det_orthogonal_mul_diagonal_mul_transpose (hU : U * Uᵀ = 1) (d : ι → R) :
    (U * diagonal d * Uᵀ).det = ∏ i, d i := by
  rw [det_mul_right_comm, hU, one_mul, det_diagonal]

/-- Shifting an orthogonal conjugate of a diagonal matrix shifts the diagonal. -/
theorem orthogonal_mul_diagonal_mul_transpose_add_smul_one (hU : U * Uᵀ = 1) (d : ι → R) (t : R) :
    U * diagonal d * Uᵀ + t • 1 = U * diagonal (fun i => d i + t) * Uᵀ := by
  have h : diagonal (fun i => d i + t) = diagonal d + t • (1 : Matrix ι ι R) := by
    rw [smul_one_eq_diagonal, diagonal_add]
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

/-- The quadratic form of an orthogonal conjugate of a diagonal matrix, in the rotated
coordinates. -/
theorem dotProduct_mul_diagonal_mul_transpose_mulVec (U : Matrix ι ι R) (d y : ι → R) :
    y ⬝ᵥ (U * diagonal d * Uᵀ) *ᵥ y = ∑ i, d i * (Uᵀ *ᵥ y) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

end OrthogonalDiagonal

/-- The inverse of an orthogonal conjugate of an invertible diagonal matrix. -/
theorem inv_orthogonal_mul_diagonal_mul_transpose {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {U : Matrix ι ι K} (hU : U * Uᵀ = 1) {d : ι → K} (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * Uᵀ)⁻¹ = U * diagonal (fun i => (d i)⁻¹) * Uᵀ := by
  have h : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => mul_inv_cancel₀ (hd i))
  have := inv_transpose_mul_mul_orthogonal (diagonal d) Uᵀ (by rwa [transpose_transpose])
  rwa [transpose_transpose, h] at this

/-- A PSD weight is diagonalized by an orthogonal matrix: `tr (C N) = ∑ⱼ wⱼ (Uᵀ N U)ⱼⱼ` with
`w ≥ 0` the eigenvalues of `C`, so `∑ w = tr C`. -/
theorem exists_trace_mul_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    ∃ (U : Matrix ι ι ℝ) (w : ι → ℝ), Uᵀ * U = 1 ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = C.trace ∧
      ∀ N : Matrix ι ι ℝ, (C * N).trace = ∑ j, w j * (Uᵀ * N * U) j j := by
  have hH := hC.isHermitian
  obtain ⟨U, hU, -, hC'⟩ := hH.exists_orthogonal_mul_diagonal
  refine ⟨U, hH.eigenvalues, hU, hC.eigenvalues_nonneg,
    by simpa using (hH.trace_eq_sum_eigenvalues).symm, fun N => ?_⟩
  have h : (C * N).trace = ((U * Matrix.diagonal hH.eigenvalues * Uᵀ) * N).trace :=
    congrArg (fun X : Matrix ι ι ℝ => (X * N).trace) hC'
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diagonal_mul]

end Matrix

end
