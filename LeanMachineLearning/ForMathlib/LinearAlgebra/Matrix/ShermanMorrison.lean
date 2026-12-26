/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# Sherman-Morrison applied to the added vector

For a rank one update of an invertible matrix, the inverse of the updated matrix sends the added
column `u` to a multiple of `A⁻¹ u`. This is the leave-one-out identity of random matrix theory.

## Main results

* `Matrix.inv_add_vecMulVec_mulVec`: `(A + u vᵀ)⁻¹ u = (1 + vᵀ A⁻¹ u)⁻¹ A⁻¹ u`.

## References

* J. Sherman and W. J. Morrison, *Adjustment of an inverse matrix corresponding to a change in one
  element of a given matrix*, Ann. Math. Statist. 21 (1950). The matrix identity is Tau Ceti's
  `Matrix.inv_add_vecMulVec`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Sherman-Morrison on the added vector**: `(A + u vᵀ)⁻¹ u = (1 + vᵀ A⁻¹ u)⁻¹ A⁻¹ u`. -/
theorem inv_add_vecMulVec_mulVec {A : Matrix n n R} (hA : IsUnit A) {u v : n → R}
    (hd : IsUnit (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))) :
    (A + vecMulVec u v)⁻¹ *ᵥ u = Ring.inverse (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • (A⁻¹ *ᵥ u) := by
  rw [inv_add_vecMulVec A hA u v hd, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  rw [op_smul_eq_smul, smul_smul, ← dotProduct_mulVec, sub_eq_iff_eq_add]
  set t := v ⬝ᵥ (A⁻¹ *ᵥ u) with ht
  rw [← add_smul, ← mul_one_add, Ring.inverse_mul_cancel _ hd, one_smul]

end Matrix
