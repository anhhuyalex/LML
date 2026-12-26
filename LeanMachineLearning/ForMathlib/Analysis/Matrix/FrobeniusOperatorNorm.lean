/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.Frobenius

/-!
# The Frobenius norm of a product and the operator norm of one factor

The Frobenius norm is an ideal norm: `‖A B‖_F ≤ ‖A‖ ‖B‖_F` and `‖A B‖_F ≤ ‖A‖_F ‖B‖`, where `‖·‖` is
the `ℓ²` operator norm. This improves `Matrix.frobenius_norm_mul`, since the operator norm is at
most the Frobenius norm.

## Main results

* `Matrix.frobenius_norm_mul_le_l2_opNorm_mul`: the operator norm of the left factor.
* `Matrix.frobenius_norm_mul_le_mul_l2_opNorm`: the operator norm of the right factor.

## References

* R. van Handel, *Probability in High Dimension*, proof of Lemma 9.26 (matrix Hölder inequality).
-/

public section

namespace Matrix

variable {l m n 𝕜 : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]

/-- The Frobenius norm of a product is at most the `ℓ²` operator norm of the left factor times the
Frobenius norm of the right factor. -/
theorem frobenius_norm_mul_le_l2_opNorm_mul [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (open scoped Norms.Frobenius in ‖A * B‖) ≤
      (open scoped Norms.L2Operator in ‖A‖) * (open scoped Norms.Frobenius in ‖B‖) := by
  have hA : 0 ≤ (open scoped Norms.L2Operator in ‖A‖) :=
    open scoped Norms.L2Operator in norm_nonneg A
  open scoped Norms.Frobenius in
  refine le_of_sq_le_sq ?_ (mul_nonneg hA (norm_nonneg B))
  rw [mul_pow, frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (WithLp.toLp 2 (B.col j))) 2

/-- The Frobenius norm of a product is at most the Frobenius norm of the left factor times the `ℓ²`
operator norm of the right factor. -/
theorem frobenius_norm_mul_le_mul_l2_opNorm [DecidableEq n] (A : Matrix l m 𝕜)
    (B : Matrix m n 𝕜) :
    (open scoped Norms.Frobenius in ‖A * B‖) ≤
      (open scoped Norms.Frobenius in ‖A‖) * (open scoped Norms.L2Operator in ‖B‖) := by
  classical
  have h := frobenius_norm_mul_le_l2_opNorm_mul Bᴴ Aᴴ
  simp only [← conjTranspose_mul, frobenius_norm_conjTranspose, l2_opNorm_conjTranspose] at h
  exact h.trans_eq (mul_comm _ _)

end Matrix
