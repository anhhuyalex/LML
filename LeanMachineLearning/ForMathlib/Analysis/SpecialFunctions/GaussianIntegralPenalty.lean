/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GaussianIntegralPosDef
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LogDet

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A Gaussian integral with quadratic penalties

For a matrix `X` with `m` rows and `n` columns, `∫ exp (-κ ‖z‖² - ‖X z‖²) dz` is
`π ^ (n / 2) det (κ + Xᵀ X) ^ (-1 / 2)`. The determinant is `κ ^ (n - m) det (κ + X Xᵀ)`, and
`log det ≤ trace - m`. So the integral grows at least like `κ ^ (-(n - m) / 2)` for small `κ`,
and the constant only contains the sum of the squares of the entries of `X`.
-/

public section

open MeasureTheory Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `det (κ + Xᵀ X) κ ^ m = det (κ + X Xᵀ) κ ^ n` for a matrix `X` with `m` rows and `n` columns. -/
theorem det_smul_one_add_transpose_mul_mul_pow {R : Type*} [Field R] {κ : R} (hκ : κ ≠ 0)
    (X : Matrix m n R) :
    (κ • (1 : Matrix n n R) + Xᵀ * X).det * κ ^ Fintype.card m =
      (κ • (1 : Matrix m m R) + X * Xᵀ).det * κ ^ Fintype.card n := by
  have h1 : κ • (1 : Matrix n n R) + Xᵀ * X = κ • (1 + (κ⁻¹ • Xᵀ) * X) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  have h2 : κ • (1 : Matrix m m R) + X * Xᵀ = κ • (1 + X * (κ⁻¹ • Xᵀ)) := by
    rw [smul_add, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  rw [h1, h2, det_smul, det_smul, det_one_add_mul_comm]
  ring

end Matrix

/-- **A lower bound for the Gaussian integral with quadratic penalties.** For a matrix `X` with `m`
rows and `n` columns, `log ∫ exp (-κ ‖z‖² - ‖X z‖²) dz` is at least
`(n log π - (n - m) log κ - (κ - 1) m - ‖X‖²) / 2`, with the Hilbert--Schmidt norm of `X`. -/
theorem le_log_integral_exp_neg_mul_sq_norm_sub_sum_sq {m n : Type*} [Fintype m] [Fintype n] {κ : ℝ}
    (hκ : 0 < κ) (X : Matrix m n ℝ) :
    (Fintype.card n * Real.log Real.pi - (Fintype.card n - Fintype.card m) * Real.log κ -
        (κ - 1) * Fintype.card m - ∑ k, ∑ i, X k i ^ 2) / 2 ≤
      Real.log (∫ z : EuclideanSpace ℝ n,
        Real.exp (-(κ * ‖z‖ ^ 2 + ∑ k, (∑ i, X k i * z i) ^ 2))) := by
  classical
  have hP : (κ • (1 : Matrix m m ℝ) + X * Xᵀ).PosDef := by
    simpa using posDef_smul_one_add_smul_mul_transpose (zero_le_one' ℝ) hκ X
  have hQ : (κ • (1 : Matrix n n ℝ) + Xᵀ * X).PosDef := by
    simpa using posDef_smul_one_add_smul_mul_transpose (zero_le_one' ℝ) hκ Xᵀ
  have hA := hQ.smul (two_pos (α := ℝ))
  have h1 := integral_exp_neg_half_dotProduct_mulVec_of_posDef _ hA
  have e (z : EuclideanSpace ℝ n) : (1 / 2 : ℝ) * (z ⬝ᵥ ((2 : ℝ) • (κ • (1 : Matrix n n ℝ) +
      Xᵀ * X)) *ᵥ z) = κ * ‖z‖ ^ 2 + ∑ k, (∑ i, X k i * z i) ^ 2 := by
    have h2 : (z : n → ℝ) ⬝ᵥ (z : n → ℝ) = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have h3 : (z : n → ℝ) ⬝ᵥ (Xᵀ * X) *ᵥ z = ∑ k, (∑ i, X k i * z i) ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_congr rfl fun k _ => (sq _).symm
    rw [smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_add,
      dotProduct_smul, h2, h3]
    simp only [smul_eq_mul]
    ring
  simp only [e] at h1
  have h2 := congrArg Real.log (det_smul_one_add_transpose_mul_mul_pow hκ.ne' X)
  rw [Real.log_mul hQ.det_pos.ne' (by positivity), Real.log_mul hP.det_pos.ne' (by positivity),
    Real.log_pow, Real.log_pow] at h2
  have h3 := hP.log_det_le_re_trace_sub_card
  have h4 : (κ • (1 : Matrix m m ℝ) + X * Xᵀ).trace =
      κ * Fintype.card m + ∑ k, ∑ i, X k i ^ 2 := by
    simp [trace, Matrix.mul_apply, sq, Finset.sum_add_distrib, mul_comm κ]
  simp only [RCLike.re_to_real, h4] at h3
  have h5 := hQ.det_pos
  rw [h1, det_smul, Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hQ.det_pos.ne', Real.log_pow, Real.log_pow,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  linarith only [h2, h3]
