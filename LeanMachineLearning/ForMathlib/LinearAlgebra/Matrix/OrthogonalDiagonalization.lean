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

* `Matrix.IsSymm.exists_orthogonal_diagonalization`: a real symmetric matrix is `U diag(l) Uᵀ` with
  `U` orthogonal;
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

/-- **Orthogonal diagonalization** of a real symmetric matrix. -/
theorem IsSymm.exists_orthogonal_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix n n ℝ) (l : n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * diagonal l * Uᵀ := by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  have h : (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix n n ℝ) =
      1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, mul_eq_one_comm.1 h, h, ?_⟩
  conv_lhs => rw [hH.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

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
  have hs : C.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hC.isHermitian]
  obtain ⟨U, w, hU, hU', hCU⟩ := hs.exists_orthogonal_diagonalization
  have h := Matrix.trace_mul_eq_of_diagonalization hCU
  have hw : Uᵀ * C * U = diagonal w := by
    calc Uᵀ * C * U = (Uᵀ * U) * diagonal w * (Uᵀ * U) := by rw [hCU]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.one_mul, Matrix.mul_one]
  refine ⟨U, w, hU', fun j => ?_, by simpa [hU'] using (h 1).symm, h⟩
  have h1 := (hC.conjTranspose_mul_mul_same U).diag_nonneg (i := j)
  rwa [conjTranspose_eq_transpose_of_trivial, hw, diagonal_apply_eq] at h1

end Matrix

end
