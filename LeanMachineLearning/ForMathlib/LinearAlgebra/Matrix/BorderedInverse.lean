/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CoResolvent
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Option
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# The corner entry of the inverse of a bordered matrix

Adding one row and one column to an invertible matrix `A`,
`M = [[A, b], [c, d]]`, the corner entry of `M⁻¹` is the inverse of the scalar Schur complement
`d - c ⬝ᵥ A⁻¹ *ᵥ b`, and equals `det A / det M`; the whole inverse and its
trace are explicit. This is the algebraic core of the cavity method
for resolvents.

In the other direction, the inverse of a principal block of `M` is read off `M⁻¹`
(`Matrix.inv_toBlocks₁₁_nonsing_inv` of Tau Ceti); for the minor obtained by removing the index `k`,
`(M⁽ᵏ⁾)⁻¹ᵢⱼ = Rᵢⱼ - Rᵢₖ Rₖⱼ / Rₖₖ` with `R = M⁻¹` (`inv_submatrix_ne_apply`).

For `M = [[-w, B], [C, -w]]` the diagonal blocks of `M⁻¹` are the resolvents of `B C` and `C B`
at `w²` (`inv_toBlocks₁₁_fromBlocks_neg_smul_one`,
`trace_toBlocks₂₂_inv_fromBlocks_neg_smul_one`): the linearisation of a product of matrices.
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
  have h : IsUnit (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d)).det := by
    rw [det_fromBlocks_replicate A b c d hA]
    exact hA.mul hS.isUnit
  have hs : (of fun _ _ : k => d) - replicateRow k c * A⁻¹ * replicateCol k b =
      (d - c ⬝ᵥ A⁻¹ *ᵥ b) • 1 := by
    rw [Matrix.mul_assoc, ← replicateCol_mulVec]
    ext i j
    simp [Matrix.mul_apply, dotProduct, Subsingleton.elim j i]
  have hs' : ((d - c ⬝ᵥ A⁻¹ *ᵥ b) • (1 : Matrix k k α))⁻¹ = (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ • 1 :=
    inv_eq_right_inv (by simp [smul_smul, hS])
  have h1 : (of fun _ _ => (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ : Matrix k k α) =
      (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ • 1 := by
    ext i j
    simp [Subsingleton.elim j i]
  rw [inv_fromBlocks₁₁_eq h hA, hs, hs', h1]
  simp [Matrix.mul_assoc]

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
    calc _ = (replicateRow k c * (A⁻¹ * (A⁻¹ * replicateCol k b))).trace := by
          rw [trace_mul_comm, Matrix.mul_assoc]
      _ = _ := by
          simp only [← replicateCol_mulVec, Matrix.trace, Fintype.sum_unique, diag_apply]
          rfl
  have hcorner : (of fun _ _ : k => (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹).trace =
      (d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹ := by
    rw [Matrix.trace, Fintype.sum_unique, diag_apply, of_apply]
  rw [inv_fromBlocks_replicate A b c d hA hS, trace_fromBlocks, hcorner]
  simp only [trace_add, trace_smul, htr, smul_eq_mul]
  ring

/-- The corner entry of the bordered inverse is `det A / det M`: the cofactor formula. -/
theorem inv_fromBlocks_replicate_apply_inr_eq_div (hA : IsUnit A.det)
    (hS : d - c ⬝ᵥ A⁻¹ *ᵥ b ≠ 0) :
    (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d))⁻¹
      (Sum.inr default) (Sum.inr default) =
      A.det / (fromBlocks A (replicateCol k b) (replicateRow k c) (of fun _ _ => d)).det := by
  rw [inv_fromBlocks_replicate_apply_inr A b c d hA hS, det_fromBlocks_replicate A b c d hA,
    div_mul_cancel_left₀ hA.ne_zero]

section Minor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The entries of the inverse of a minor**: removing the index `k`,
`(M⁽ᵏ⁾)⁻¹ᵢⱼ = Rᵢⱼ - Rᵢₖ Rₖⱼ / Rₖₖ` with `R = M⁻¹`. -/
theorem inv_submatrix_ne_apply {K : Type*} [Field K] (M : Matrix n n K) (hM : IsUnit M.det)
    {k : n} (hk : M⁻¹ k k ≠ 0) (i j : {j // j ≠ k}) :
    (M.submatrix (Subtype.val : {j // j ≠ k} → n) Subtype.val)⁻¹ i j =
      M⁻¹ i j - M⁻¹ i k * M⁻¹ k j / M⁻¹ k k := by
  set e : {j // j ≠ k} ⊕ Unit ≃ n :=
    (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe k)
  have hS : IsUnit (M⁻¹.submatrix e e).det := by
    rw [det_submatrix_equiv_self]
    exact M.isUnit_nonsing_inv_det hM
  have h22 : (M⁻¹.submatrix e e).toBlocks₂₂ = M⁻¹ k k • 1 := by
    ext u v
    simp [e, toBlocks₂₂, Subsingleton.elim v u]
  have h := congrFun₂ (inv_toBlocks₁₁_nonsing_inv hS (by simpa [h22] using hk)) i j
  have hinv : (M⁻¹ k k • (1 : Matrix Unit Unit K))⁻¹ = (M⁻¹ k k)⁻¹ • 1 :=
    inv_eq_right_inv (by simp [smul_smul, hk])
  rw [inv_submatrix_equiv, nonsing_inv_nonsing_inv _ hM, h22, hinv] at h
  refine h.trans ?_
  simp [e, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, Matrix.mul_apply, div_eq_mul_inv]
  ring

end Minor

section Linearisation

variable {l n K : Type*} [Fintype l] [DecidableEq l] [Fintype n] [DecidableEq n] [Field K]
  (B : Matrix l n K) (C : Matrix n l K) {w : K}

/-- A right inverse of `[[-w, B], [C, -w]]`, given `E` with `(B C - w²) E = w`. -/
private theorem fromBlocks_neg_smul_one_mul (hw : w ≠ 0) (E : Matrix l l K)
    (hE : B * C * E = w • 1 + w ^ 2 • E) :
    fromBlocks (-w • 1) B C (-w • 1) *
      fromBlocks E (w⁻¹ • (E * B)) (w⁻¹ • (C * E)) (-w⁻¹ • 1 + w⁻¹ ^ 2 • (C * E * B)) = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
      smul_add, smul_smul, ← Matrix.mul_assoc, hE, Matrix.add_mul] <;>
    match_scalars <;> field_simp <;> ring

omit [DecidableEq n] in
/-- `E = w (B C - w²)⁻¹` solves `B C E = w + w² E`. -/
private theorem mul_smul_inv_sub_sq (h : IsUnit (B * C - w ^ 2 • 1).det) :
    B * C * (w • (B * C - w ^ 2 • 1)⁻¹) =
      w • 1 + w ^ 2 • (w • (B * C - w ^ 2 • 1)⁻¹) := by
  simp only [Matrix.mul_smul, Matrix.mul_assoc, mul_mul_inv_sub_smul_one h, smul_add,
    smul_comm w (w ^ 2)]

/-- **Linearisation of a product**: the top left block of `[[-w, B], [C, -w]]⁻¹` is
`w (B C - w²)⁻¹`. -/
theorem inv_toBlocks₁₁_fromBlocks_neg_smul_one (hw : w ≠ 0)
    (h : IsUnit (B * C - w ^ 2 • 1).det) :
    (fromBlocks (-w • 1) B C (-w • 1))⁻¹.toBlocks₁₁ = w • (B * C - w ^ 2 • 1)⁻¹ := by
  rw [inv_eq_right_inv (fromBlocks_neg_smul_one_mul B C hw _ (mul_smul_inv_sub_sq B C h)),
    toBlocks_fromBlocks₁₁]

/-- **The two resolvents of a product**: the traces of the diagonal blocks of
`[[-w, B], [C, -w]]⁻¹` differ by `(#l - #n) / w`, the contribution of the null space. -/
theorem trace_toBlocks₂₂_inv_fromBlocks_neg_smul_one (hw : w ≠ 0)
    (h : IsUnit (B * C - w ^ 2 • 1).det) :
    (fromBlocks (-w • 1) B C (-w • 1))⁻¹.toBlocks₂₂.trace =
      (fromBlocks (-w • 1) B C (-w • 1))⁻¹.toBlocks₁₁.trace +
        ((Fintype.card l : K) - Fintype.card n) / w := by
  rw [inv_eq_right_inv (fromBlocks_neg_smul_one_mul B C hw _ (mul_smul_inv_sub_sq B C h)),
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have h₂₂ : -w⁻¹ • 1 + w⁻¹ ^ 2 • (C * (w • (B * C - w ^ 2 • 1)⁻¹) * B) =
      w • (C * B - w ^ 2 • 1)⁻¹ := by
    rw [inv_mul_sub_smul_one hw2 h, Matrix.mul_smul, Matrix.smul_mul]
    match_scalars <;> field_simp
  simp only [h₂₂, trace_smul, trace_inv_mul_sub_smul_one hw2 h, smul_eq_mul]
  field_simp
  ring

end Linearisation

end Matrix
