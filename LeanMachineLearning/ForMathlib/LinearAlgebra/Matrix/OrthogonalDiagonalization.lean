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

Facts about an orthogonal change of basis, for matrices with arbitrary finite index types:

* `Matrix.IsHermitian.exists_orthogonal_mul_diagonal`: a real Hermitian matrix is `U diag(d) Uᵀ`
  with `U` orthogonal and `d` its eigenvalues, and `Matrix.IsSymm.exists_orthogonal_diagonalization`
  is the form for a symmetric matrix;
* the determinant, inverse, shift and quadratic form of `U diag(d) Uᵀ`;
* `Matrix.pow_eq_of_diagonalization`, `Matrix.trace_pow_eq_of_diagonalization`: the powers of
  `U diag(l) Uᵀ` and their traces;
* `Matrix.trace_mul_eq_of_diagonalization`: `tr (U diag(l) Uᵀ N) = ∑ⱼ lⱼ (Uᵀ N U)ⱼⱼ`;
* `Matrix.abs_le_one_of_diagonalization`: the eigenvalues of a symmetric stochastic matrix lie in
  `[-1, 1]`;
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

/-- **Orthogonal diagonalization** of a real symmetric matrix. -/
theorem IsSymm.exists_orthogonal_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix n n ℝ) (l : n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * diagonal l * Uᵀ := by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  obtain ⟨U, h1, h2, h3⟩ := hH.exists_orthogonal_mul_diagonal
  exact ⟨U, hH.eigenvalues, h2, h1, h3⟩

section Powers

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]
  {A : Matrix n n R} {U : Matrix n m R} {l : m → R}

/-- The powers of `U diag(l) Uᵀ`, for an orthogonal matrix `U`. -/
theorem pow_eq_of_diagonalization (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : A = U * diagonal l * Uᵀ) (k : ℕ) : A ^ k = U * diagonal (l ^ k) * Uᵀ := by
  induction k with
  | zero => simp [hU]
  | succ k ih =>
    rw [pow_succ, ih, hA]
    calc U * diagonal (l ^ k) * Uᵀ * (U * diagonal l * Uᵀ) =
        U * diagonal (l ^ k) * (Uᵀ * U) * diagonal l * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hU', Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
        simp only [Pi.pow_apply, pow_succ, Matrix.mul_assoc, Pi.mul_def]

/-- The trace of a power of `U diag(l) Uᵀ` is the sum of the powers of the numbers `l i`. -/
theorem trace_pow_eq_of_diagonalization (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : A = U * diagonal l * Uᵀ) (k : ℕ) : (A ^ k).trace = ∑ i, l i ^ k := by
  have h : (Uᵀ * (U * diagonal (l ^ k))) = diagonal (l ^ k) := by
    rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
  rw [pow_eq_of_diagonalization hU hU' hA, Matrix.trace_mul_comm, h, trace_diagonal]
  rfl

end Powers

/-- The trace of the product of `U diag(l) Uᵀ` with a matrix `N` is `∑ⱼ lⱼ (Uᵀ N U)ⱼⱼ`. The matrix
`U` can be any matrix. -/
theorem trace_mul_eq_of_diagonalization {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [CommRing R] {A : Matrix n n R} {U : Matrix n m R} {l : m → R} (hA : A = U * diagonal l * Uᵀ)
    (N : Matrix n n R) : (A * N).trace = ∑ j, l j * (Uᵀ * N * U) j j := by
  rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- **The eigenvalues of a symmetric stochastic matrix** lie in `[-1, 1]`: evaluate the equation
`A u = l u` at a coordinate where `|u|` is maximal. -/
theorem abs_le_one_of_diagonalization {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {U : Matrix n m ℝ} {l : m → ℝ} (hU' : Uᵀ * U = 1)
    (hA : A = U * diagonal l * Uᵀ) (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i, ∑ j, A i j = 1) (k : m) :
    |l k| ≤ 1 := by
  have hAU (i : n) : ∑ j, A i j * U j k = l k * U i k := by
    have h : A * U = U * diagonal l := by rw [hA, Matrix.mul_assoc, hU', Matrix.mul_one]
    have h2 := congrFun (congrFun h i) k
    rwa [Matrix.mul_diagonal, Matrix.mul_apply, mul_comm] at h2
  have hne : ∃ i, U i k ≠ 0 := by
    by_contra! h
    have h2 := congrFun (congrFun hU' k) k
    simp [Matrix.mul_apply, h] at h2
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |U i k|)
    ⟨i₀, Finset.mem_univ _⟩
  have hpos : 0 < |U i k| := (abs_pos.2 hi₀).trans_le (hi i₀ (Finset.mem_univ _))
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← abs_mul, ← hAU i, ← h1 i, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 i j)]
  exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (h0 i j)

/-- A PSD weight is diagonalized by an orthogonal matrix: `tr (C N) = ∑ⱼ wⱼ (Uᵀ N U)ⱼⱼ` with
`w ≥ 0` the eigenvalues of `C`, so `∑ w = tr C`. -/
theorem exists_trace_mul_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    ∃ (U : Matrix ι ι ℝ) (w : ι → ℝ), Uᵀ * U = 1 ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = C.trace ∧
      ∀ N : Matrix ι ι ℝ, (C * N).trace = ∑ j, w j * (Uᵀ * N * U) j j := by
  have hH := hC.isHermitian
  obtain ⟨U, hU, -, hC'⟩ := hH.exists_orthogonal_mul_diagonal
  exact ⟨U, hH.eigenvalues, hU, hC.eigenvalues_nonneg,
    by simpa using (hH.trace_eq_sum_eigenvalues).symm, trace_mul_eq_of_diagonalization hC'⟩

end Matrix

end
