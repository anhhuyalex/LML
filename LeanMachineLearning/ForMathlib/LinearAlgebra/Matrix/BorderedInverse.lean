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
`d - c ⬝ᵥ A⁻¹ *ᵥ b`, and equals `det A / det M`. This is the algebraic core of the cavity method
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
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, invOf_eq_nonsing_inv, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [det_fromBlocks₁₁, hS, det_unique (of fun (_ _ : k) => d - c ⬝ᵥ A⁻¹ *ᵥ b), of_apply]

/-- **Corner entry of a bordered inverse:** `(M⁻¹)₀₀ = (d - c A⁻¹ b)⁻¹`. -/
theorem inv_fromBlocks_replicate_apply_inr (hA : IsUnit A.det) (hS : d - c ⬝ᵥ A⁻¹ *ᵥ b ≠ 0) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d))⁻¹
      (Sum.inr default) (Sum.inr default) = (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ := by
  have : Invertible A := A.invertibleOfIsUnitDet hA
  have hS' : (of fun (_ _ : k) => d) - replicateRow k c * ⅟A * replicateCol k b =
      of fun _ _ => d - c ⬝ᵥ A⁻¹ *ᵥ b := by
    ext i j
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, invOf_eq_nonsing_inv, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have : Invertible ((of fun (_ _ : k) => d) - replicateRow k c * ⅟A * replicateCol k b) := by
    rw [hS']
    refine invertibleOfIsUnitDet _ ?_
    rw [det_unique]
    exact hS.isUnit
  have := fromBlocks₁₁Invertible A (replicateCol k b) (replicateRow k c)
    (of fun (_ _ : k) => d)
  rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq]
  have key : ∀ (X : Matrix k k α) [Invertible X] (s : α), s ≠ 0 → (X = of fun _ _ => s) →
      (⅟X) default default = s⁻¹ := by
    intro X _ s hs hX
    have : ⅟X = of fun _ _ => s⁻¹ := by
      refine invOf_eq_right_inv ?_
      ext i j
      obtain rfl := Subsingleton.elim i default
      obtain rfl := Subsingleton.elim j default
      simp [hX, Matrix.mul_apply, mul_inv_cancel₀ hs]
    rw [this, of_apply]
  exact key _ _ hS hS'

/-- The corner entry of the bordered inverse is `det A / det M`: the cofactor formula. -/
theorem inv_fromBlocks_replicate_apply_inr_eq_div (hA : IsUnit A.det)
    (hS : d - c ⬝ᵥ A⁻¹ *ᵥ b ≠ 0) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d))⁻¹
      (Sum.inr default) (Sum.inr default) =
      A.det / (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d)).det := by
  rw [inv_fromBlocks_replicate_apply_inr A b c d hA hS, det_fromBlocks_replicate A b c d hA,
    div_mul_cancel_left₀ hA.ne_zero]

end Matrix
