/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Option

/-!
# The corner entry of the inverse of a bordered matrix

Adding one row and one column to an invertible matrix `A`,
`M = [[A, b], [c, d]]`, the corner entry of `M⁻¹` is the inverse of the scalar Schur complement
`d - c ⬝ᵥ A⁻¹ *ᵥ b`, and equals `det A / det M`; the whole inverse and its
trace are explicit. This is the algebraic core of the cavity method
for resolvents.

In the other direction, the inverse of a principal block of `M` is read off `M⁻¹`
(`inv_toBlocks₁₁`); for the minor obtained by removing the index `k`,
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

section Minor

variable {l n R : Type*} [Fintype l] [DecidableEq l] [Fintype n] [DecidableEq n] [CommRing R]

/-- **The inverse of a principal block**: if `M` and the block `(M⁻¹)₂₂` are invertible, then
`(M₁₁)⁻¹ = (M⁻¹)₁₁ - (M⁻¹)₁₂ (M⁻¹)₂₂⁻¹ (M⁻¹)₂₁`. -/
theorem inv_toBlocks₁₁ (M : Matrix (l ⊕ n) (l ⊕ n) R) (hM : IsUnit M.det)
    (h : IsUnit M⁻¹.toBlocks₂₂.det) :
    M.toBlocks₁₁⁻¹ =
      M⁻¹.toBlocks₁₁ - M⁻¹.toBlocks₁₂ * M⁻¹.toBlocks₂₂⁻¹ * M⁻¹.toBlocks₂₁ := by
  have h1 := M.mul_nonsing_inv hM
  set N := M⁻¹
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_inj] at h1
  obtain ⟨h11, h12, -, -⟩ := h1
  refine inv_eq_right_inv ?_
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h12,
    Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, mul_nonsing_inv_cancel_right _ _ h, h11]

/-- **The entries of the inverse of a minor**: removing the index `k`,
`(M⁽ᵏ⁾)⁻¹ᵢⱼ = Rᵢⱼ - Rᵢₖ Rₖⱼ / Rₖₖ` with `R = M⁻¹`. -/
theorem inv_submatrix_ne_apply {K : Type*} [Field K] (M : Matrix n n K) (hM : IsUnit M.det)
    {k : n} (hk : M⁻¹ k k ≠ 0) (i j : {j // j ≠ k}) :
    (M.submatrix (Subtype.val : {j // j ≠ k} → n) Subtype.val)⁻¹ i j =
      M⁻¹ i j - M⁻¹ i k * M⁻¹ k j / M⁻¹ k k := by
  set e : {j // j ≠ k} ⊕ Unit ≃ n :=
    (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe k)
  have hinv : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := inv_submatrix_equiv M e e
  have h22 : ((M.submatrix e e)⁻¹.toBlocks₂₂).det = M⁻¹ k k := by
    rw [hinv, det_unique]
    rfl
  have h := congrFun₂ (inv_toBlocks₁₁ (M.submatrix e e)
    (by rwa [det_submatrix_equiv_self]) (by rw [h22]; exact hk.isUnit)) i j
  rw [hinv] at h
  have h1 : ((M⁻¹.submatrix e e).toBlocks₂₂)⁻¹ = of fun _ _ => (M⁻¹ k k)⁻¹ :=
    inv_eq_right_inv <| by
      ext u v
      rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim u v, one_apply_eq]
      exact mul_inv_cancel₀ hk
  rw [h1] at h
  refine h.trans ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique,
    div_eq_inv_mul, mul_comm (M⁻¹ k k)⁻¹, mul_right_comm]
  rfl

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
  have h1 : (B * C - w ^ 2 • 1) * (w • (B * C - w ^ 2 • 1)⁻¹) = w • 1 := by
    rw [Matrix.mul_smul, mul_nonsing_inv _ h]
  rwa [Matrix.sub_mul, sub_eq_iff_eq_add, Matrix.smul_mul (w ^ 2), Matrix.one_mul] at h1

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
  have hE := mul_smul_inv_sub_sq B C h
  rw [inv_eq_right_inv (fromBlocks_neg_smul_one_mul B C hw _ hE), toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₂]
  set E := w • (B * C - w ^ 2 • 1)⁻¹ with hEdef
  have hE' : E * (B * C) = w • 1 + w ^ 2 • E := by
    have h1 : E * (B * C - w ^ 2 • 1) = w • 1 := by
      rw [hEdef, Matrix.smul_mul, nonsing_inv_mul _ h]
    rwa [Matrix.mul_sub, sub_eq_iff_eq_add, Matrix.mul_smul, Matrix.mul_one] at h1
  have htr : (C * E * B).trace = w * Fintype.card l + w ^ 2 * E.trace := by
    rw [trace_mul_cycle, trace_mul_comm, hE', trace_add, trace_smul, trace_smul, trace_one,
      smul_eq_mul, smul_eq_mul]
  rw [trace_add, trace_smul, trace_smul, trace_one, htr, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Linearisation

end Matrix
