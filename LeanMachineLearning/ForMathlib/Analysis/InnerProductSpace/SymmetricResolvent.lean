/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Lower bounds for `T - z` when `T` is symmetric

For a symmetric operator `T` on a complex inner product space and any `z : ℂ`,

`Im ⟪x, T x - z x⟫ = -Im z ‖x‖²`,  hence  `|Im z| ‖x‖ ≤ ‖T x - z x‖`.

No completeness, boundedness or finite dimension is used. The second inequality is the resolvent
bound `‖(T - z)⁻¹‖ ≤ 1 / |Im z|`.
-/

@[expose] public section

open scoped InnerProductSpace
open Complex

namespace LinearMap.IsSymmetric

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E}

/-- `Im ⟪x, (T - z) x⟫ = -Im z ‖x‖²` for symmetric `T`. -/
theorem im_inner_self_sub_smul (hT : T.IsSymmetric) (z : ℂ) (x : E) :
    (⟪x, T x - z • x⟫_ℂ).im = -z.im * ‖x‖ ^ 2 := by
  have h : (⟪x, T x⟫_ℂ).im = 0 := hT.im_inner_self_apply x
  have hx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [inner_sub_right, inner_smul_right, sub_im, h, hx, mul_im, ofReal_re, ofReal_im]
  ring

/-- `Im (z ⟪(T - z) x, x⟫) = Im z ⟪T x, x⟫` for symmetric `T`. For `T` positive and `Im z > 0` this
is nonnegative: the resolvent of `T` is the transform of a measure on `[0, ∞)`. -/
theorem im_mul_inner_sub_smul_self (hT : T.IsSymmetric) (z : ℂ) (x : E) :
    (z * ⟪T x - z • x, x⟫_ℂ).im = z.im * (⟪T x, x⟫_ℂ).re := by
  have h : (⟪T x, x⟫_ℂ).im = 0 := hT.im_inner_apply_self x
  have hx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [inner_sub_left, inner_smul_left, hx, mul_im, sub_re, sub_im, mul_re, conj_re, conj_im,
    ofReal_re, ofReal_im, h]
  ring

/-- `|Im z| ‖x‖ ≤ ‖(T - z) x‖` for symmetric `T`. -/
theorem abs_im_mul_norm_le_norm_sub_smul (hT : T.IsSymmetric) (z : ℂ) (x : E) :
    |z.im| * ‖x‖ ≤ ‖T x - z • x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h0
  calc |z.im| * ‖x‖ * ‖x‖ = |(⟪x, T x - z • x⟫_ℂ).im| := by
        rw [hT.im_inner_self_sub_smul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖x‖)]
        ring
    _ ≤ ‖⟪x, T x - z • x⟫_ℂ‖ := abs_im_le_norm _
    _ ≤ ‖x‖ * ‖T x - z • x‖ := norm_inner_le_norm _ _
    _ = ‖T x - z • x‖ * ‖x‖ := mul_comm _ _

end LinearMap.IsSymmetric
