/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Decomposition of `F Fᵀ` in an orthonormal frame

If `|F x|²` lies between `s₀ |x|²` and `s₁ |x|²` with `s₀ > 0`, then `F Fᵀ = U diag(s) Uᵀ` with
`Uᵀ U = 1` and every `sᵢ` in `[s₀, s₁]`. This is the part of the singular value decomposition of a
matrix of full column rank which concerns the left singular vectors.

## Main results

* `Matrix.exists_frame_diagonal_of_le`: the decomposition of `F Fᵀ`.
* `Matrix.exists_frame_diagonal_mul_of_le`: the same for `B A Aᵀ Bᵀ`, from bounds on `|B x|²` and
  `|Aᵀ x|²` separately.
-/

public section

open scoped MatrixOrder

namespace Matrix

variable {d r m : Type*} [Fintype d] [Fintype r] [DecidableEq r] [Fintype m]

/-- **The left singular frame of a matrix of full column rank.** -/
theorem exists_frame_diagonal_of_le (F : Matrix d r ℝ) {s0 s1 : ℝ} (hs0 : 0 < s0)
    (hlow : ∀ x, s0 * (x ⬝ᵥ x) ≤ (F *ᵥ x) ⬝ᵥ (F *ᵥ x))
    (hup : ∀ x, (F *ᵥ x) ⬝ᵥ (F *ᵥ x) ≤ s1 * (x ⬝ᵥ x)) :
    ∃ (U : Matrix d r ℝ) (s : r → ℝ), Uᵀ * U = 1 ∧ (∀ i, s i ∈ Set.Icc s0 s1) ∧
      F * Fᵀ = U * diagonal s * Uᵀ := by
  have hH : (Fᵀ * F).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self F
  set W : Matrix r r ℝ := (hH.eigenvectorUnitary : Matrix r r ℝ) with hW
  set s := hH.eigenvalues with hs
  have hWW : Wᵀ * W = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.property
  have hWW' : W * Wᵀ = 1 := mul_eq_one_comm.1 hWW
  have hdiag : Wᵀ * (Fᵀ * F) * W = diagonal s := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using h
  have hsmem (i : r) : s i ∈ Set.Icc s0 s1 := by
    set w := W *ᵥ Pi.single i 1 with hw
    have hww : w ⬝ᵥ w = 1 := by
      rw [hw, dotProduct_mulVec, vecMul_mulVec, hWW]
      rw [vecMul_one, single_dotProduct, Pi.single_eq_same, one_mul]
    have hFw : (F *ᵥ w) ⬝ᵥ (F *ᵥ w) = s i := by
      have h : (F *ᵥ w) ⬝ᵥ (F *ᵥ w) =
          Pi.single i 1 ⬝ᵥ ((Wᵀ * (Fᵀ * F) * W) *ᵥ Pi.single i 1) := by
        rw [hw, mulVec_mulVec, dotProduct_mulVec]
        rw [vecMul_mulVec, ← dotProduct_mulVec]
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [h, hdiag, mulVec_single_one, single_dotProduct]
      rw [one_mul, col_apply, diagonal_apply_eq]
    have h1 := hlow w
    have h2 := hup w
    rw [hww, mul_one, hFw] at h1 h2
    exact ⟨h1, h2⟩
  have hpos (i : r) : 0 < s i := hs0.trans_le (hsmem i).1
  set e : r → ℝ := fun i => (√(s i))⁻¹ with he
  have hese : (fun i => e i * s i * e i) = fun _ => 1 := by
    funext i
    have h : √(s i) ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
    simp only [he]
    field_simp
    exact (Real.sq_sqrt (hpos i).le).symm
  refine ⟨F * W * diagonal e, s, ?_, hsmem, ?_⟩
  · have h : (F * W * diagonal e)ᵀ * (F * W * diagonal e) =
        diagonal e * (Wᵀ * (Fᵀ * F) * W) * diagonal e := by
      simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [h, hdiag, diagonal_mul_diagonal]
    rw [diagonal_mul_diagonal, hese, diagonal_one]
  · have h : F * W * diagonal e * diagonal s * (F * W * diagonal e)ᵀ =
        F * W * (diagonal e * diagonal s * diagonal e) * (Wᵀ * Fᵀ) := by
      simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [h, diagonal_mul_diagonal, diagonal_mul_diagonal, hese]
    rw [diagonal_one, Matrix.mul_one, Matrix.mul_assoc F, ← Matrix.mul_assoc W]
    rw [hWW', Matrix.one_mul]

/-- **The left singular frame of a product** `B A` through the middle space `r`: if `|B x|²` is in
`[b₀, b₁] |x|²` and `|Aᵀ x|²` is in `[a₀, a₁] |x|²`, then `B A (B A)ᵀ = U diag(s) Uᵀ` with
`Uᵀ U = 1` and `sᵢ ∈ [b₀ a₀, b₁ a₁]`. -/
theorem exists_frame_diagonal_mul_of_le (B : Matrix d r ℝ) (A : Matrix r m ℝ) {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hb1 : 0 ≤ b1)
    (hBlow : ∀ x, b0 * (x ⬝ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x))
    (hBup : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ b1 * (x ⬝ᵥ x))
    (hAlow : ∀ x, a0 * (x ⬝ᵥ x) ≤ (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x))
    (hAup : ∀ x, (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) ≤ a1 * (x ⬝ᵥ x)) :
    ∃ (U : Matrix d r ℝ) (s : r → ℝ), Uᵀ * U = 1 ∧ (∀ i, s i ∈ Set.Icc (b0 * a0) (b1 * a1)) ∧
      B * A * (B * A)ᵀ = U * diagonal s * Uᵀ := by
  have hpsd : 0 ≤ A * Aᵀ := by
    rw [nonneg_iff_posSemidef, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose A
  set R : Matrix r r ℝ := CFC.sqrt (A * Aᵀ) with hR
  have hRR : R * R = A * Aᵀ := CFC.sqrt_mul_sqrt_self _ hpsd
  have hRT : Rᵀ = R := by
    have h : R.IsHermitian := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h
  have hRx (x : r → ℝ) : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by
    have h (C : Matrix r r ℝ) : (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [h R, hRT, hRR]
    rw [← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose]
  have hF (x : r → ℝ) : (B * R) *ᵥ x = B *ᵥ (R *ᵥ x) := (mulVec_mulVec x B R).symm
  have hBA : B * R * (B * R)ᵀ = B * A * (B * A)ᵀ := by
    rw [transpose_mul, transpose_mul, hRT]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR]
    simp only [Matrix.mul_assoc]
  rw [← hBA]
  refine exists_frame_diagonal_of_le (B * R) (mul_pos hb0 ha0) (fun x => ?_) fun x => ?_
  · rw [hF, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((hAlow x).trans_eq (hRx x).symm) hb0.le).trans (hBlow _)
  · rw [hF, mul_assoc]
    exact (hBup _).trans (mul_le_mul_of_nonneg_left ((hRx x).trans_le (hAup x)) hb1)

end Matrix
