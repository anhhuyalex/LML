/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SymmetricResolvent
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.PosDef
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

A rank-one perturbation of `A` moves `tr R` by at most `1/|η|`, and changing one column of `X`
moves the resolvent trace of `c X Xᴴ` by at most `2/|η|`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder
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
  rw [h3, Complex.conj_im, h1, Complex.conj_im] at h2
  exact mul_left_cancel₀ (neg_ne_zero.2 hz) (h2.symm.trans (neg_mul _ _).symm)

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

/-- The diagonal entries of the resolvent do not vanish. -/
theorem inv_apply_self_ne_zero (hA : A.IsHermitian) (hz : z.im ≠ 0) (k : n) :
    (A - z • 1)⁻¹ k k ≠ 0 := by
  intro h
  have hdet : IsUnit (A - z • 1).det := (hA.det_sub_smul_one_ne_zero hz).isUnit
  have hsum : ∑ i, ‖(A - z • 1)⁻¹ i k‖ ^ 2 = 0 := by
    have h' := hA.im_inv_apply_self hz k
    rw [h, Complex.zero_im] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_left hz
  have hcol : ∀ i, (A - z • 1)⁻¹ i k = 0 := fun i => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hsum i
      (Finset.mem_univ i)
  have h1 := congrFun₂ ((A - z • 1).mul_nonsing_inv hdet) k k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp [hcol] at h1

/-- **The resolvent is normal**: its rows and its columns have the same norms. -/
theorem sum_norm_sq_inv_apply_row (hA : A.IsHermitian) (hz : z.im ≠ 0) (k : n) :
    ∑ i, ‖(A - z • 1)⁻¹ k i‖ ^ 2 = ∑ i, ‖(A - z • 1)⁻¹ i k‖ ^ 2 := by
  have hH : ((A - z • (1 : Matrix n n ℂ))⁻¹)ᴴ = (A - (conj z) • 1)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_sub, hA.eq, conjTranspose_smul,
      conjTranspose_one]
    rfl
  have h := hA.sum_norm_sq_inv_conj_mulVec hz (Pi.single k 1)
  have hcol : ∀ B : Matrix n n ℂ, B *ᵥ (Pi.single k 1 : n → ℂ) = fun i => B i k := fun B => by
    funext i
    simp
  simp only [hcol, ← hH, conjTranspose_apply, norm_star] at h
  exact h

/-- `Im ∑ᵢ wᵢ R_ii ≥ 0` for nonnegative weights and `Im z > 0`. -/
theorem im_sum_mul_inv_apply_nonneg (hA : A.IsHermitian) (hz : 0 < z.im) {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ (∑ i, (w i : ℂ) * (A - z • 1)⁻¹ i i).im := by
  rw [Complex.im_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.im_ofReal_mul, hA.im_inv_apply_self hz.ne' k]
  exact mul_nonneg (hw k) (mul_nonneg hz.le (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- `‖-z - ∑ᵢ wᵢ R_ii‖ ≥ Im z` for nonnegative weights and `Im z > 0`. -/
theorem le_norm_neg_sub_sum_mul_inv_apply (hA : A.IsHermitian) (hz : 0 < z.im) {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : z.im ≤ ‖-z - ∑ i, (w i : ℂ) * (A - z • 1)⁻¹ i i‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have h := hA.im_sum_mul_inv_apply_nonneg hz hw
  rw [Complex.sub_im, Complex.neg_im, abs_of_nonpos (by linarith)]
  linarith

/-- **`Im Tr R ≥ 0`** for `Im z > 0`. -/
theorem im_trace_inv_nonneg (hA : A.IsHermitian) (hz : 0 < z.im) :
    0 ≤ ((A - z • 1)⁻¹).trace.im := by
  simpa [Matrix.trace] using
    hA.im_sum_mul_inv_apply_nonneg hz (w := fun _ => 1) fun _ => zero_le_one

/-- Adding a nonnegative multiple of the trace of the resolvent to `z` does not decrease the
imaginary part: `Im z ≤ Im (z + c tr (A - z)⁻¹)`. -/
theorem le_im_add_ofReal_mul_trace_inv (hA : A.IsHermitian) (hz : 0 < z.im) {c : ℝ}
    (hc : 0 ≤ c) : z.im ≤ (z + c * ((A - z • 1)⁻¹).trace).im := by
  rw [Complex.add_im, Complex.im_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg hc (hA.im_trace_inv_nonneg hz))

/-- The normalized trace of the resolvent at `z` is at most `1 / |Im z|`. -/
theorem norm_inv_card_mul_trace_inv_le (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    ‖(Fintype.card n : ℂ)⁻¹ * ((A - z • 1)⁻¹).trace‖ ≤ |z.im|⁻¹ := by
  rcases isEmpty_or_nonempty n with h | h
  · simp
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    hA.norm_inv_apply_self_le hz i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Cauchy--Schwarz for `v^* R² v`:** `‖v^* R² v‖ ≤ ‖R v‖²`, because the resolvent of a Hermitian
matrix is normal. -/
theorem norm_star_dotProduct_inv_inv_mulVec_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    ‖star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ ((A - z • 1)⁻¹ *ᵥ v)‖ ≤
      ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 := by
  set w := (A - z • 1)⁻¹ *ᵥ v with hw
  set u := (A - (conj z) • 1)⁻¹ *ᵥ v with hu
  have hH : ((A - (conj z) • (1 : Matrix n n ℂ))⁻¹)ᴴ = (A - z • 1)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_sub, hA.eq, conjTranspose_smul,
      conjTranspose_one, ← starRingEnd_apply, Complex.conj_conj]
  have e : star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ w = star u ⬝ᵥ w := by
    rw [hu, star_mulVec, hH, dotProduct_mulVec]
  have hun : ∑ i, ‖u i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := hA.sum_norm_sq_inv_conj_mulVec hz v
  rw [e]
  calc ‖star u ⬝ᵥ w‖ ≤ ∑ i, (‖u i‖ ^ 2 + ‖w i‖ ^ 2) / 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Pi.star_apply, norm_mul, norm_star]
        linarith [two_mul_le_add_sq ‖u i‖ ‖w i‖]
    _ = ∑ i, ‖w i‖ ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hun]
        ring

/-- **A rank-one perturbation moves the trace of the resolvent by at most `1 / |Im z|`**,
whatever the size of the perturbation. -/
theorem norm_trace_inv_add_vecMulVec_sub_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    ‖((A + vecMulVec v (star v) - z • 1)⁻¹).trace - ((A - z • 1)⁻¹).trace‖ ≤ |z.im|⁻¹ := by
  have hA' : (A + vecMulVec v (star v)).IsHermitian :=
    hA.add (posSemidef_vecMulVec_self_star v).isHermitian
  have hB : IsUnit (A - z • 1).det := (hA.det_sub_smul_one_ne_zero hz).isUnit
  have hC : IsUnit (A + vecMulVec v (star v) - z • 1).det :=
    (hA'.det_sub_smul_one_ne_zero hz).isUnit
  set w := (A - z • 1)⁻¹ *ᵥ v with hw
  set q := star v ⬝ᵥ w with hq
  have him : q.im = z.im * ∑ i, ‖w i‖ ^ 2 := hA.im_star_dotProduct_inv_mulVec hz v
  have hq1 : 1 + q ≠ 0 := fun h => by
    have h0 : q.im = 0 := by simpa using congrArg Complex.im h
    have hw0 : w = 0 := by
      have hs := (mul_eq_zero.1 (him.symm.trans h0)).resolve_left hz
      funext i
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖w i‖).1 hs i
        (Finset.mem_univ i)
    simp [hq, hw0] at h
  -- the new resolvent applied to `v`
  have hCv : (A + vecMulVec v (star v) - z • 1)⁻¹ *ᵥ v = (1 + q)⁻¹ • w := by
    have h1 : (A + vecMulVec v (star v) - z • 1) *ᵥ w = (1 + q) • v := by
      have hBw : (A - z • 1) *ᵥ w = v := by
        rw [hw, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
      rw [add_sub_right_comm, add_mulVec, hBw, vecMulVec_mulVec, ← hq, add_smul, one_smul,
        op_smul_eq_smul]
    have h2 := congrArg ((A + vecMulVec v (star v) - z • 1)⁻¹ *ᵥ ·) h1
    simp only [mulVec_mulVec, nonsing_inv_mul _ hC, one_mulVec, mulVec_smul] at h2
    rw [h2, inv_smul_smul₀ hq1]
  have hdiff : (A + vecMulVec v (star v) - z • 1)⁻¹ - (A - z • 1)⁻¹ =
      -((A + vecMulVec v (star v) - z • 1)⁻¹ * vecMulVec v (star v) * (A - z • 1)⁻¹) := by
    have e : vecMulVec v (star v) = (A + vecMulVec v (star v) - z • 1) - (A - z • 1) := by abel
    conv_rhs => arg 1; arg 1; arg 2; rw [e]
    rw [Matrix.mul_sub, nonsing_inv_mul _ hC, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hB, Matrix.mul_one, neg_sub]
  have htr : ((A + vecMulVec v (star v) - z • 1)⁻¹ * vecMulVec v (star v) *
      (A - z • 1)⁻¹).trace = (1 + q)⁻¹ * (star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ w) := by
    rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, hCv, smul_dotProduct, smul_eq_mul,
      dotProduct_comm w, ← dotProduct_mulVec]
  have hcs : ‖star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ w‖ ≤ ∑ i, ‖w i‖ ^ 2 :=
    hA.norm_star_dotProduct_inv_inv_mulVec_le hz v
  rw [← trace_sub, hdiff, trace_neg, norm_neg, htr, norm_mul, norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.2 hq1), ← div_eq_mul_inv, le_div_iff₀ (abs_pos.2 hz)]
  refine (mul_le_mul_of_nonneg_right hcs (abs_nonneg _)).trans ?_
  have h := Complex.abs_im_le_norm (1 + q)
  rwa [Complex.add_im, Complex.one_im, zero_add, him, abs_mul, mul_comm,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg ‖w i‖)] at h

/-- **Changing one column** of `X` moves the trace of the resolvent of `c X Xᴴ`, `c ≥ 0`, by at
most `2 / |Im z|`. -/
theorem _root_.Matrix.norm_trace_inv_smul_mul_conjTranspose_sub_le {k : Type*} [Fintype k]
    (hz : z.im ≠ 0) {c : ℝ} (hc : 0 ≤ c) {X Y : Matrix n k ℂ} (j : k)
    (h : ∀ i, ∀ l ≠ j, X i l = Y i l) :
    ‖(((c : ℂ) • (X * Xᴴ) - z • 1)⁻¹).trace - (((c : ℂ) • (Y * Yᴴ) - z • 1)⁻¹).trace‖ ≤
      2 * |z.im|⁻¹ := by
  classical
  set Z : Matrix n k ℂ := X.updateCol j 0 with hZ
  have hA : ((c : ℂ) • (Z * Zᴴ)).IsHermitian :=
    (isHermitian_mul_conjTranspose_self Z).smul (Complex.conj_ofReal c)
  have key (W : Matrix n k ℂ) (hW : ∀ i, ∀ l ≠ j, W i l = X i l) :
      ‖(((c : ℂ) • (W * Wᴴ) - z • 1)⁻¹).trace - (((c : ℂ) • (Z * Zᴴ) - z • 1)⁻¹).trace‖ ≤
        |z.im|⁻¹ := by
    set v : n → ℂ := fun i => (√c : ℂ) * W i j with hv
    have e : (c : ℂ) • (W * Wᴴ) = (c : ℂ) • (Z * Zᴴ) + vecMulVec v (star v) := by
      ext a b
      have hs : (√c : ℂ) * (√c : ℂ) = c := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
        vecMulVec_apply, smul_eq_mul, hv, Pi.star_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun l => Z a l * (starRingEnd ℂ) (Z b l))
          (Finset.mem_univ j)]
      have h0 : Z a j = 0 := by simp [hZ]
      have h1 : ∑ l ∈ Finset.univ.erase j, W a l * (starRingEnd ℂ) (W b l) =
          ∑ l ∈ Finset.univ.erase j, Z a l * (starRingEnd ℂ) (Z b l) :=
        Finset.sum_congr rfl fun l hl => by
          have hl' := Finset.ne_of_mem_erase hl
          rw [hZ, updateCol_ne hl', updateCol_ne hl', hW a l hl', hW b l hl']
      rw [h0, zero_mul, zero_add, h1, ← hs]
      ring
    rw [e]
    exact hA.norm_trace_inv_add_vecMulVec_sub_le hz v
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((c : ℂ) • (Z * Zᴴ) - z • 1)⁻¹).trace _).trans ?_
  rw [two_mul]
  exact add_le_add (key X fun _ _ _ => rfl)
    ((norm_sub_rev _ _).trans_le (key Y fun i l hl => (h i l hl).symm))

end Matrix.IsHermitian

namespace Matrix.PosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

open scoped ComplexOrder in
/-- **`Im (z tr (A - z)⁻¹) ≥ 0`** for `A` positive semidefinite and `Im z > 0`: the resolvent
of a measure on `[0, ∞)`. Each diagonal entry is treated by
`LinearMap.IsSymmetric.im_mul_inner_sub_smul_self`, without the spectral theorem. -/
theorem im_mul_trace_inv_nonneg (hA : A.PosSemidef) (hz : 0 < z.im) :
    0 ≤ (z * ((A - z • 1)⁻¹).trace).im := by
  set G : Matrix n n ℂ := (A - z • 1)⁻¹ with hG
  have hdet : IsUnit (A - z • 1).det := (hA.1.det_sub_smul_one_ne_zero hz.ne').isUnit
  rw [Matrix.trace, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  -- the `k`-th column of the resolvent solves `(A - z) x = e_k`
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 (G *ᵥ Pi.single k 1) with hx
  have hsol : toEuclideanLin A x - z • x = EuclideanSpace.single k 1 := by
    have h : (A - z • 1) *ᵥ (G *ᵥ Pi.single k 1) = Pi.single k 1 := by
      rw [mulVec_mulVec, hG, mul_nonsing_inv _ hdet, one_mulVec]
    rw [sub_mulVec, smul_mulVec, one_mulVec] at h
    exact congrArg (WithLp.toLp 2) h
  have h := (isSymmetric_toEuclideanLin_iff.2 hA.1).im_mul_inner_sub_smul_self z x
  have hxk : x k = G k k := by simp [hx]
  rw [hsol, EuclideanSpace.inner_single_left, map_one, one_mul, hxk] at h
  rw [diag_apply, h]
  exact mul_nonneg hz.le ((isPositive_toEuclideanLin_iff.2 hA).re_inner_nonneg_left x)

end Matrix.PosSemidef
