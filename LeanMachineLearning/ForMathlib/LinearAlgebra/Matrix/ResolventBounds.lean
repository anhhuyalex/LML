/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SymmetricResolvent
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Basic

/-!
# Elementary bounds on the resolvent of a Hermitian matrix

For a Hermitian `A` and `z` with `0 < Im z = η`, the resolvent `R = (A - z)⁻¹` exists and
satisfies, without the spectral theorem,

* `Im (v^* R v) = η ‖R v‖²`, in particular `Im R_kk = η ∑_l |R_kl|²` (the Ward identity);
* `‖R v‖ ≤ ‖v‖/|η|`, hence `|R_kk| ≤ 1/|η|`, `∑ᵢ |R_ik|² ≤ 1/η²` and `∑_{ik} |R_ik|² ≤ N/η²`.

These are the bounds that make the cavity method quantitative: no smallness of the off-diagonal
entries of `R` is assumed, only the Frobenius bound is used.
-/

@[expose] public section

open scoped Matrix ComplexConjugate
open Matrix

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

omit [DecidableEq n] in
/-- `w^* w` is the real number `∑ ‖wᵢ‖²`. -/
theorem star_dotProduct_self_eq (w : n → ℂ) :
    star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]

/-- **Imaginary part of the quadratic form of `A - z`:** `Im (w^* (A - z) w) = -Im z ‖w‖²`. -/
theorem im_star_dotProduct_mulVec_sub_smul_one (hA : A.IsHermitian) (z : ℂ) (w : n → ℂ) :
    (star w ⬝ᵥ (A - z • 1) *ᵥ w).im = -z.im * ∑ i, ‖w i‖ ^ 2 := by
  have h1 : (A - z • (1 : Matrix n n ℂ)) *ᵥ w = A *ᵥ w - z • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : (star w ⬝ᵥ A *ᵥ w).im = 0 := hA.im_star_dotProduct_mulVec_self w
  rw [h1, dotProduct_sub, dotProduct_smul, star_dotProduct_self_eq, Complex.sub_im, h2,
    smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `A - z` is injective on vectors when `Im z ≠ 0`. -/
theorem sub_smul_one_mulVec_eq_zero (hA : A.IsHermitian) (hz : z.im ≠ 0) {w : n → ℂ}
    (hw : (A - z • 1) *ᵥ w = 0) : w = 0 := by
  have h := hA.im_star_dotProduct_mulVec_sub_smul_one z w
  rw [hw, dotProduct_zero, Complex.zero_im] at h
  have hs : ∑ i, ‖w i‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h.symm with h0 | h0
    · exact absurd (neg_eq_zero.1 h0) hz
    · exact h0
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖w i‖)).1 hs i
    (Finset.mem_univ i)
  simpa using this

/-- **The resolvent exists off the real axis:** `det (A - z) ≠ 0` when `Im z ≠ 0`. -/
theorem det_sub_smul_one_ne_zero (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    (A - z • 1).det ≠ 0 := fun h => by
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact hv (hA.sub_smul_one_mulVec_eq_zero hz hv0)

/-- **Ward identity for quadratic forms.** For `R = (A - z)⁻¹`, `Im z ≠ 0`:
`Im (v^* R v) = Im z * ‖R v‖²`. -/
theorem im_star_dotProduct_inv_mulVec (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    (star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v).im = z.im * ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 := by
  have hdet : IsUnit (A - z • 1).det := (hA.det_sub_smul_one_ne_zero hz).isUnit
  set w := (A - z • 1)⁻¹ *ᵥ v with hw
  have hv : v = (A - z • 1) *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 : star v ⬝ᵥ w = conj (star w ⬝ᵥ v) := by
    simp only [dotProduct, map_sum, map_mul, Pi.star_apply, Complex.star_def,
      Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 := hA.im_star_dotProduct_mulVec_sub_smul_one z w
  rw [← hv] at h2
  rw [h1, Complex.conj_im, h2]
  ring

/-- **Ward identity for the diagonal:** `Im R_kk = Im z ∑ᵢ ‖R_ik‖²`. -/
theorem im_inv_apply_self (hA : A.IsHermitian) (hz : z.im ≠ 0) (k : n) :
    ((A - z • 1)⁻¹ k k).im = z.im * ∑ i, ‖(A - z • 1)⁻¹ i k‖ ^ 2 := by
  have h := hA.im_star_dotProduct_inv_mulVec hz (Pi.single k 1)
  have hcol : (A - z • 1)⁻¹ *ᵥ (Pi.single k 1 : n → ℂ) = fun i => (A - z • 1)⁻¹ i k := by
    funext i
    simp
  have hdiag : star (Pi.single k 1 : n → ℂ) ⬝ᵥ (A - z • 1)⁻¹ *ᵥ (Pi.single k 1 : n → ℂ) =
      (A - z • 1)⁻¹ k k := by
    rw [hcol]
    simp [dotProduct, Pi.single_apply]
  rw [hdiag, hcol] at h
  exact h

/-- **Operator bound** `‖R v‖² ≤ ‖v‖² / (Im z)²`, from
`LinearMap.IsSymmetric.abs_im_mul_norm_le_norm_sub_smul`. -/
theorem sum_norm_sq_inv_mulVec_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) / z.im ^ 2 := by
  have hdet : IsUnit (A - z • 1).det := (hA.det_sub_smul_one_ne_zero hz).isUnit
  set w := (A - z • 1)⁻¹ *ᵥ v with hw
  have hv : A *ᵥ w - z • w = v := by
    have h1 : (A - z • (1 : Matrix n n ℂ)) *ᵥ w = v := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.2 hA).abs_im_mul_norm_le_norm_sub_smul z
    (WithLp.toLp 2 w)
  have h2 : Matrix.toEuclideanLin A (WithLp.toLp 2 w) - z • WithLp.toLp 2 w =
      WithLp.toLp 2 v := by
    rw [← hv]
    rfl
  rw [h2] at h
  have h3 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa using h3

/-- **Column bound:** `∑ᵢ ‖R_ik‖² ≤ 1/(Im z)²`. -/
theorem sum_norm_sq_inv_apply_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (k : n) :
    ∑ i, ‖(A - z • 1)⁻¹ i k‖ ^ 2 ≤ ((z.im)⁻¹) ^ 2 := by
  have h := hA.sum_norm_sq_inv_mulVec_le hz (Pi.single k 1)
  have h1 : ∑ i, ‖(Pi.single k 1 : n → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (by simp)]
    simp
  rw [h1, one_div, ← inv_pow] at h
  simpa using h

/-- **`|R_kk| ≤ 1/|Im z|`**. -/
theorem norm_inv_apply_self_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (k : n) :
    ‖(A - z • 1)⁻¹ k k‖ ≤ |z.im|⁻¹ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [inv_pow, sq_abs, ← inv_pow]
  exact (Finset.single_le_sum (f := fun i => ‖(A - z • 1)⁻¹ i k‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ k)).trans (hA.sum_norm_sq_inv_apply_le hz k)

/-- **Frobenius bound:** `∑_{ik} ‖R_ik‖² ≤ N/(Im z)²`. -/
theorem sum_norm_sq_inv_le (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    ∑ k, ∑ i, ‖(A - z • 1)⁻¹ i k‖ ^ 2 ≤ Fintype.card n * ((z.im)⁻¹) ^ 2 := by
  calc _ ≤ ∑ _k : n, ((z.im)⁻¹) ^ 2 :=
        Finset.sum_le_sum fun k _ => hA.sum_norm_sq_inv_apply_le hz k
    _ = _ := by simp

/-- **`Im Tr R ≥ 0`** for `Im z > 0`. -/
theorem im_trace_inv_nonneg (hA : A.IsHermitian) (hz : 0 < z.im) :
    0 ≤ ((A - z • 1)⁻¹).trace.im := by
  rw [Matrix.trace, Complex.im_sum]
  exact Finset.sum_nonneg fun k _ => by
    simp only [Matrix.diag_apply]
    rw [hA.im_inv_apply_self hz.ne' k]
    exact mul_nonneg hz.le (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Adding a nonnegative multiple of the trace of the resolvent to `z` does not decrease the
imaginary part: `Im z ≤ Im (z + c tr (A - z)⁻¹)`. -/
theorem le_im_add_ofReal_mul_trace_inv (hA : A.IsHermitian) (hz : 0 < z.im) {c : ℝ}
    (hc : 0 ≤ c) : z.im ≤ (z + c * ((A - z • 1)⁻¹).trace).im := by
  rw [Complex.add_im, Complex.im_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg hc (hA.im_trace_inv_nonneg hz))

end Matrix.IsHermitian
