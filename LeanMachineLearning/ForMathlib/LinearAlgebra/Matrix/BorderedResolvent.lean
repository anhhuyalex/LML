/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.BorderedInverse
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventBounds
public import Mathlib.Logic.Equiv.Option

/-!
# The resolvent of a Hermitian matrix bordered by a real row and column

Let `A` be Hermitian, `a` a real vector, `d` real, `B = [[A, a], [aᵀ, d]]` and `Im z = η > 0`.
With `R = (A - z)⁻¹` and `X = d - z - aᵀ R a`:

* `|X| ≥ η (1 + ‖R a‖²)` and the corner entry of `(B - z)⁻¹` is `X⁻¹`;
* the same formula for any diagonal entry `k` of a resolvent, if the row `k` is real
  (`inv_sub_smul_one_apply_self`).

Removing one row and one column changes a trace of the resolvent weighted by `|wᵢ| ≤ c` by at most
`c/η`, whatever the size of the matrix (`norm_sum_mul_inv_apply_sub_le`; `w = 1` is the trace).
-/

@[expose] public section

open scoped Matrix ComplexConjugate
open Matrix Complex

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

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

/-- **The Schur complement for the row `k`.** If the row `k` of a Hermitian matrix `A` is real, then
`R k k = (A k k - z - aᵀ R' a)⁻¹`, where `R = (A - z)⁻¹`, `a` is the row `k` without its diagonal
entry, and `R'` is the resolvent of the minor without the row and the column `k`. -/
theorem inv_sub_smul_one_apply_self (hA : A.IsHermitian) (hz : 0 < z.im) (k : n)
    (hreal : ∀ j, star (A k j) = A k j) :
    (A - z • 1)⁻¹ k k = (A k k - z - (fun j : {j // j ≠ k} => A k j) ⬝ᵥ
      (A.submatrix ((↑) : {j // j ≠ k} → n) (↑) - z • 1)⁻¹ *ᵥ fun j : {j // j ≠ k} => A k j)⁻¹ := by
  let e : {j // j ≠ k} ⊕ Unit ≃ n :=
    (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe k)
  have hblock : A.submatrix e e = Matrix.fromBlocks (A.submatrix ((↑) : {j // j ≠ k} → n) (↑))
      (replicateCol Unit fun j : {j // j ≠ k} => A k j)
      (replicateRow Unit fun j : {j // j ≠ k} => A k j) (of fun _ _ => ((A k k).re : ℂ)) := by
    ext (i | i) (j | j)
    · rfl
    · exact (hA.apply _ _).symm.trans (hreal _)
    · rfl
    · exact (conj_eq_iff_re.1 (hreal k)).symm
  have hsub : (A.submatrix e e - z • 1)⁻¹ = ((A - z • 1)⁻¹).submatrix e e := by
    rw [← inv_submatrix_equiv]
    congr 1
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  have h := (hA.submatrix ((↑) : {j // j ≠ k} → n)).inv_fromBlocks_sub_smul_one_apply_inr hz
    (v := fun j : {j // j ≠ k} => A k j) (funext fun j => hreal j) (A k k).re
  rw [← hblock, hsub, conj_eq_iff_re.1 (hreal k)] at h
  exact h

/-- **Removing a row and a column changes a weighted trace of the resolvent by at most
`c / Im z`**, for weights bounded by `c`: the difference is `(∑ᵢ wᵢ Rᵢₖ Rₖᵢ) / Rₖₖ`, and the
Ward identity bounds it. No size dependence. -/
theorem norm_sum_mul_inv_apply_sub_le (hA : A.IsHermitian) (hz : 0 < z.im) (k : n) {w : n → ℂ}
    {c : ℝ} (hw : ∀ i, ‖w i‖ ≤ c) :
    ‖∑ i, w i * (A - z • 1)⁻¹ i i - ∑ i : {j // j ≠ k}, w i *
        (A.submatrix ((↑) : {j // j ≠ k} → n)
        ((↑) : {j // j ≠ k} → n) - z • 1)⁻¹ i i‖ ≤
      c / z.im := by
  set R : Matrix n n ℂ := (A - z • 1)⁻¹ with hR
  have hc : 0 ≤ c := (norm_nonneg _).trans (hw k)
  have hk : R k k ≠ 0 := hA.inv_apply_self_ne_zero hz.ne' k
  have hminor : A.submatrix ((↑) : {j // j ≠ k} → n)
        ((↑) : {j // j ≠ k} → n) - z • 1 =
      (A - z • 1).submatrix ((↑) : {j // j ≠ k} → n)
        ((↑) : {j // j ≠ k} → n) := by
    ext i j
    simp [Matrix.one_apply, Subtype.val_injective.eq_iff]
  have hentry : ∀ i : {j // j ≠ k},
      (A.submatrix ((↑) : {j // j ≠ k} → n)
        ((↑) : {j // j ≠ k} → n) - z • 1)⁻¹ i i =
        R i i - R i k * R k i / R k k := fun i => by
    rw [hminor]
    exact inv_submatrix_ne_apply _ (hA.det_sub_smul_one_ne_zero hz.ne').isUnit hk i i
  have hdiff : ∑ i, w i * R i i - ∑ i : {j // j ≠ k}, w i *
        (A.submatrix ((↑) : {j // j ≠ k} → n)
        ((↑) : {j // j ≠ k} → n) - z • 1)⁻¹ i i =
      (∑ i, w i * (R i k * R k i)) / R k k := by
    simp only [hentry, mul_sub, Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => w i * R i i) k,
      Fintype.sum_eq_add_sum_subtype_ne (fun i => w i * (R i k * R k i)) k, add_div,
      Finset.sum_div, mul_div_assoc, mul_div_cancel_right₀ _ hk]
    simp only [mul_div_assoc]
    ring
  have hsum : ‖∑ i, w i * (R i k * R k i)‖ ≤ c * ∑ i, ‖R i k‖ ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖w i * (R i k * R k i)‖
        ≤ ∑ i, c * ((‖R i k‖ ^ 2 + ‖R k i‖ ^ 2) / 2) := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_mul]
          exact mul_le_mul (hw i) (by nlinarith [sq_nonneg (‖R i k‖ - ‖R k i‖)])
            (by positivity) hc
      _ = c * ∑ i, ‖R i k‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            hA.sum_norm_sq_inv_apply_row hz.ne' k]
          ring
  rw [hdiff, norm_div, div_le_iff₀ (norm_pos_iff.2 hk), div_mul_eq_mul_div, le_div_iff₀ hz]
  refine (mul_le_mul_of_nonneg_right hsum hz.le).trans ?_
  rw [mul_assoc, mul_comm _ z.im, ← hA.im_inv_apply_self hz.ne' k]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_im_le_norm _)) hc

end Matrix.IsHermitian
