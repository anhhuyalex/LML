/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The corner entry of the inverse of a bordered matrix

Adding one row and one column to an invertible matrix `A`,
`M = [[A, b], [c, d]]`, the corner entry of `M⁻¹` is the inverse of the scalar Schur complement
`d - c ⬝ᵥ A⁻¹ *ᵥ b`, and equals `det A / det M`; the whole inverse and its
trace are explicit. This is the algebraic core of the cavity method
for resolvents.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {m k α : Type*} [Fintype m] [DecidableEq m] [Unique k] [DecidableEq k] [Field α]
  (A : Matrix m m α) (b c : m → α) (d : α)

/-- The determinant of a bordered matrix is `det A` times the scalar Schur complement. -/
theorem det_fromBlocks_replicate (hA : IsUnit A.det) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d)).det =
      A.det * (d - c ⬝ᵥ A⁻¹ *ᵥ b) := by
  have : Invertible A := A.invertibleOfIsUnitDet hA
  have hS : (of fun (_ _ : k) => d) - replicateRow k c * ⅟A * replicateCol k b =
      of fun _ _ => d - c ⬝ᵥ A⁻¹ *ᵥ b := by
    ext i j
    simpa [Matrix.mul_apply, dotProduct, Matrix.mulVec, invOf_eq_nonsing_inv, Finset.sum_mul,
      Finset.mul_sum, mul_assoc] using Finset.sum_comm
  rw [det_fromBlocks₁₁, hS, det_unique (of fun (_ _ : k) => d - c ⬝ᵥ A⁻¹ *ᵥ b), of_apply]

/-- **The inverse of a bordered matrix** in terms of `A⁻¹` and the scalar Schur complement
`s = d - c A⁻¹ b`. -/
theorem inv_fromBlocks_replicate (hA : IsUnit A.det) (hS : d - c ⬝ᵥ A⁻¹ *ᵥ b ≠ 0) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d))⁻¹ =
      fromBlocks
        (A⁻¹ + (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ •
          (A⁻¹ * replicateCol k b * (replicateRow k c * A⁻¹)))
        (-((d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ • (A⁻¹ * replicateCol k b)))
        (-((d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ • (replicateRow k c * A⁻¹)))
        (of fun _ _ => (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹) := by
  set s : α := d - c ⬝ᵥ A⁻¹ *ᵥ b with hs
  set B : Matrix m k α := replicateCol k b
  set C : Matrix k m α := replicateRow k c
  set T : Matrix k k α := of fun _ _ => s⁻¹
  have hAinv : A * A⁻¹ = 1 := A.mul_nonsing_inv hA
  have hCAB : C * (A⁻¹ * B) = (d - s) • (1 : Matrix k k α) := by
    ext i j
    rw [hs, sub_sub_cancel, Subsingleton.elim j i]
    simp only [C, B, Matrix.mul_apply, replicateRow_apply, replicateCol_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, dotProduct, mulVec]
  have hT : T = s⁻¹ • (1 : Matrix k k α) := by
    ext i j
    simp [T, Subsingleton.elim j i]
  have hD : (of fun _ _ => d : Matrix k k α) * T = (d * s⁻¹) • 1 := by
    ext i j
    rw [Subsingleton.elim j i]
    simp [T, Matrix.mul_apply]
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · have h0 : A * (A⁻¹ * B * (C * A⁻¹)) = B * (C * A⁻¹) := by
      rw [Matrix.mul_assoc A⁻¹, ← Matrix.mul_assoc A, hAinv, Matrix.one_mul]
    rw [Matrix.mul_add, hAinv, Matrix.mul_smul, h0, Matrix.mul_neg, Matrix.mul_smul]
    abel
  · rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, hAinv, Matrix.one_mul, hT,
      Matrix.mul_smul, Matrix.mul_one, neg_add_cancel]
  · have h1 : C * (A⁻¹ * B * (C * A⁻¹)) = (d - s) • (C * A⁻¹) := by
      rw [← Matrix.mul_assoc, hCAB, Matrix.smul_mul, Matrix.one_mul]
    have h2 : (of fun _ _ => d : Matrix k k α) * (C * A⁻¹) = d • (C * A⁻¹) := by
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim (default : k) i]
      rfl
    rw [Matrix.mul_add, Matrix.mul_smul, h1, Matrix.mul_neg, Matrix.mul_smul, h2]
    have hs0 : s ≠ 0 := hS
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Matrix.zero_apply]
    field_simp
    ring
  · rw [Matrix.mul_neg, Matrix.mul_smul, hCAB, hD, smul_smul]
    have hs0 : s ≠ 0 := hS
    rw [← neg_smul, ← add_smul, show -(s⁻¹ * (d - s)) + d * s⁻¹ = 1 by field_simp; ring,
      one_smul]

/-- **Corner entry of a bordered inverse:** `(M⁻¹)₀₀ = (d - c A⁻¹ b)⁻¹`. -/
theorem inv_fromBlocks_replicate_apply_inr (hA : IsUnit A.det) (hS : d - c ⬝ᵥ A⁻¹ *ᵥ b ≠ 0) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d))⁻¹
      (Sum.inr default) (Sum.inr default) = (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ := by
  rw [inv_fromBlocks_replicate A b c d hA hS, fromBlocks_apply₂₂, of_apply]

/-- **Trace of a bordered inverse:** `tr M⁻¹ = tr A⁻¹ + (1 + c A⁻² b) / (d - c A⁻¹ b)`. -/
theorem trace_inv_fromBlocks_replicate (hA : IsUnit A.det) (hS : d - c ⬝ᵥ A⁻¹ *ᵥ b ≠ 0) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d))⁻¹.trace =
      A⁻¹.trace + (1 + c ⬝ᵥ A⁻¹ *ᵥ (A⁻¹ *ᵥ b)) / (d - c ⬝ᵥ A⁻¹ *ᵥ b) := by
  have htr : (A⁻¹ * replicateCol k b * (replicateRow k c * A⁻¹)).trace =
      c ⬝ᵥ A⁻¹ *ᵥ (A⁻¹ *ᵥ b) := by
    rw [trace_mul_comm, Matrix.trace, Fintype.sum_unique, diag_apply, Matrix.mul_assoc,
      ← replicateCol_mulVec, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply]
  have hcorner : (of fun _ _ : k => (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹).trace =
      (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ := by
    rw [Matrix.trace, Fintype.sum_unique, diag_apply, of_apply]
  rw [inv_fromBlocks_replicate A b c d hA hS, Matrix.trace, Fintype.sum_sum_type]
  simp only [diag_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
  change (A⁻¹ + _ • _).trace + (of fun _ _ : k => _).trace = _
  rw [trace_add, trace_smul, htr, hcorner, smul_eq_mul, div_eq_inv_mul]
  ring

/-- The corner entry of the bordered inverse is `det A / det M`: the cofactor formula. -/
theorem inv_fromBlocks_replicate_apply_inr_eq_div (hA : IsUnit A.det)
    (hS : d - c ⬝ᵥ A⁻¹ *ᵥ b ≠ 0) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d))⁻¹
      (Sum.inr default) (Sum.inr default) =
      A.det / (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d)).det := by
  rw [inv_fromBlocks_replicate_apply_inr A b c d hA hS, det_fromBlocks_replicate A b c d hA,
    div_mul_cancel_left₀ hA.ne_zero]

end Matrix
