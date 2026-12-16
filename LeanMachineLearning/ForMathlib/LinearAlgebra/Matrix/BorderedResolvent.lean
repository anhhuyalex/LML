/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.BorderedInverse
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventBounds

/-!
# The resolvent of a Hermitian matrix bordered by a real row and column

Let `A` be Hermitian, `a` a real vector, `d` real, `B = [[A, a], [aᵀ, d]]` and `Im z = η > 0`.
With `R = (A - z)⁻¹` and `X = d - z - aᵀ R a`:

* `|X| ≥ η (1 + ‖R a‖²)` and the corner entry of `(B - z)⁻¹` is `X⁻¹`;
* `tr (B - z)⁻¹ = tr R + (1 + aᵀ R² a) / X`, hence `|tr (B - z)⁻¹ - tr R| ≤ 1/η`.

So removing one row and one column changes the trace of the resolvent by at most `1/η`, whatever
the size of the matrix.
-/

@[expose] public section

open scoped Matrix ComplexConjugate
open Matrix Complex

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

/-- `‖(A - z̄)⁻¹ v‖ = ‖(A - z)⁻¹ v‖`: the resolvent of a Hermitian matrix is normal. -/
theorem sum_norm_sq_inv_conj_mulVec (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    ∑ i, ‖((A - (conj z) • 1)⁻¹ *ᵥ v) i‖ ^ 2 = ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 := by
  have h1 := hA.im_star_dotProduct_inv_mulVec hz v
  have h2 := hA.im_star_dotProduct_inv_mulVec (z := conj z) (by simpa using hz) v
  have hH : ((A - z • (1 : Matrix n n ℂ))⁻¹)ᴴ = (A - (conj z) • 1)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_sub, hA.eq, conjTranspose_smul,
      conjTranspose_one]
    rfl
  have h3 : star v ⬝ᵥ (A - (conj z) • 1)⁻¹ *ᵥ v = conj (star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v) := by
    rw [← hH, starRingEnd_apply, ← star_dotProduct, star_mulVec, ← dotProduct_mulVec]
  rw [h3, conj_im, h1, conj_im] at h2
  exact mul_left_cancel₀ (neg_ne_zero.2 hz) (h2.symm.trans (neg_mul _ _).symm)

/-- The Schur complement of a real border: `Im (d - z - aᵀ R a) = -Im z (1 + ‖R a‖²)`. -/
theorem im_bordered_schur (hA : A.IsHermitian) (hz : z.im ≠ 0) {v : n → ℂ} (hv : star v = v)
    (d : ℝ) :
    ((d : ℂ) - z - v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v).im =
      -(z.im * (1 + ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2)) := by
  have h := hA.im_star_dotProduct_inv_mulVec hz v
  rw [hv] at h
  rw [sub_im, sub_im, ofReal_im, h]
  ring

/-- `η (1 + ‖R a‖²) ≤ |d - z - aᵀ R a|` for `η = Im z > 0`. -/
theorem le_norm_bordered_schur (hA : A.IsHermitian) (hz : 0 < z.im) {v : n → ℂ}
    (hv : star v = v) (d : ℝ) :
    z.im * (1 + ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2) ≤
      ‖(d : ℂ) - z - v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v‖ := by
  refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
  rw [hA.im_bordered_schur hz.ne' hv, abs_neg, abs_of_nonneg
    (mul_nonneg hz.le (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg _)))]

omit [Fintype n] in
/-- The bordered matrix minus `z`, as a bordered matrix. -/
theorem fromBlocks_sub_smul_one (a : n → ℂ) (d : ℂ) (z : ℂ) :
    Matrix.fromBlocks A (replicateCol Unit a) (replicateRow Unit a) (of fun _ _ => d) - z • 1 =
      Matrix.fromBlocks (A - z • 1) (replicateCol Unit a) (replicateRow Unit a)
        (of fun _ _ => d - z) := by
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]

/-- **The corner entry of the bordered resolvent** (cofactor formula, Schur complement). -/
theorem inv_fromBlocks_sub_smul_one_apply_inr (hA : A.IsHermitian) (hz : 0 < z.im) {v : n → ℂ}
    (hv : star v = v) (d : ℝ) :
    (Matrix.fromBlocks A (replicateCol Unit v) (replicateRow Unit v) (of fun _ _ => (d : ℂ)) -
        z • 1)⁻¹
        (Sum.inr ()) (Sum.inr ()) = (d - z - v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v)⁻¹ := by
  have hS : (d : ℂ) - z - v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v ≠ 0 := norm_pos_iff.1
    (lt_of_lt_of_le (mul_pos hz (by
      have : 0 ≤ ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith)) (hA.le_norm_bordered_schur hz hv d))
  rw [fromBlocks_sub_smul_one]
  exact inv_fromBlocks_replicate_apply_inr (k := Unit) (A - z • 1) v v ((d : ℂ) - z)
    (hA.det_sub_smul_one_ne_zero hz.ne').isUnit hS

/-- **Removing a row and a column changes the trace of the resolvent by at most `1 / Im z`.** -/
theorem norm_trace_inv_fromBlocks_sub_le (hA : A.IsHermitian) (hz : 0 < z.im) {v : n → ℂ}
    (hv : star v = v) (d : ℝ) :
    ‖(Matrix.fromBlocks A (replicateCol Unit v) (replicateRow Unit v) (of fun _ _ => (d : ℂ)) -
        z • 1)⁻¹.trace - ((A - z • 1)⁻¹).trace‖ ≤ (z.im)⁻¹ := by
  set R : Matrix n n ℂ := (A - z • 1)⁻¹ with hR
  set q : ℝ := ∑ i, ‖(R *ᵥ v) i‖ ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hX := hA.le_norm_bordered_schur hz hv d
  rw [← hR, ← hq] at hX
  have hXpos : 0 < ‖(d : ℂ) - z - v ⬝ᵥ R *ᵥ v‖ :=
    lt_of_lt_of_le (mul_pos hz (by linarith)) hX
  have htr := trace_inv_fromBlocks_replicate (k := Unit) (A - z • 1) v v ((d : ℂ) - z)
    (hA.det_sub_smul_one_ne_zero hz.ne').isUnit (norm_pos_iff.1 hXpos)
  rw [fromBlocks_sub_smul_one, htr, ← hR, add_sub_cancel_left, norm_div, div_le_iff₀ hXpos]
  -- the numerator: `vᵀ R² v = (Rᴴ v)^* (R v)`
  have hH : Rᴴ = (A - (conj z) • 1)⁻¹ := by
    rw [hR, conjTranspose_nonsing_inv, conjTranspose_sub, hA.eq, conjTranspose_smul,
      conjTranspose_one]
    rfl
  have hw : ∑ i, ‖(Rᴴ *ᵥ v) i‖ ^ 2 = q := by
    rw [hH, hA.sum_norm_sq_inv_conj_mulVec hz.ne' v]
  have hdot : v ⬝ᵥ R *ᵥ (R *ᵥ v) = star (Rᴴ *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
    rw [star_mulVec, conjTranspose_conjTranspose, hv, dotProduct_mulVec]
  have hcs : ‖v ⬝ᵥ R *ᵥ (R *ᵥ v)‖ ≤ q := by
    rw [hdot]
    calc ‖star (Rᴴ *ᵥ v) ⬝ᵥ (R *ᵥ v)‖
        ≤ ∑ i, ‖star ((Rᴴ *ᵥ v) i) * (R *ᵥ v) i‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖(Rᴴ *ᵥ v) i‖ ^ 2 + ‖(R *ᵥ v) i‖ ^ 2) / 2 := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_star]
          nlinarith [sq_nonneg (‖(Rᴴ *ᵥ v) i‖ - ‖(R *ᵥ v) i‖)]
      _ = q := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, hw, ← hq]
          ring
  calc ‖1 + v ⬝ᵥ R *ᵥ (R *ᵥ v)‖ ≤ 1 + q :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    _ = (z.im)⁻¹ * (z.im * (1 + q)) := by rw [inv_mul_cancel_left₀ hz.ne']
    _ ≤ (z.im)⁻¹ * ‖(d : ℂ) - z - v ⬝ᵥ R *ᵥ v‖ :=
        mul_le_mul_of_nonneg_left hX (inv_nonneg.2 hz.le)

end Matrix.IsHermitian
