/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SymmetricResolvent
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Matrix.Resolvent.RankBound
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Elementary bounds on the resolvent of a Hermitian matrix

For a Hermitian `A` and `z` with `Im z = η ≠ 0`, the resolvent `R = (A - z)⁻¹` exists
(`Matrix.IsHermitian.isUnit_sub_smul_one_of_im_ne_zero` of Tau Ceti) and satisfies

* `Im (v^* R v) = η ‖R v‖²`; the case `Im R_kk = η ∑_l |R_kl|²` (the Ward identity) is
  `Matrix.IsHermitian.im_inv_sub_smul_one_apply_self` of Tau Ceti;
* `‖R v‖ ≤ ‖v‖/|η|`, `|R_ij| ≤ 1/|η|`, `∑ᵢ |R_ik|² ≤ 1/η²` and `∑_{ik} |R_ik|² ≤ N/η²`.

These are the bounds that make the cavity method quantitative: no smallness of the off-diagonal
entries of `R` is assumed, only the Frobenius bound is used.

Changing one column of `X` moves the resolvent trace of `c X Xᴴ` by at most `2/|η|`.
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
  simp only [h1, dotProduct_sub, dotProduct_smul, star_dotProduct_self_eq, Complex.sub_im, h2,
    smul_eq_mul, Complex.im_mul_ofReal]
  ring

/-- **Ward identity for quadratic forms.** For `R = (A - z)⁻¹`, `Im z ≠ 0`:
`Im (v^* R v) = Im z * ‖R v‖²`. -/
theorem im_star_dotProduct_inv_mulVec (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    (star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v).im = z.im * ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 := by
  have hdet : IsUnit (A - z • 1).det :=
    (isUnit_iff_isUnit_det _).1 (hA.isUnit_sub_smul_one_of_im_ne_zero hz)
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

/-- `‖(A - z̄)⁻¹ v‖ = ‖(A - z)⁻¹ v‖`: the resolvent of a Hermitian matrix is normal. -/
theorem sum_norm_sq_inv_conj_mulVec (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    ∑ i, ‖((A - (conj z) • 1)⁻¹ *ᵥ v) i‖ ^ 2 = ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 := by
  have h1 := hA.im_star_dotProduct_inv_mulVec hz v
  have h2 := hA.im_star_dotProduct_inv_mulVec (z := conj z) (by simpa using hz) v
  have h3 : star v ⬝ᵥ (A - (conj z) • 1)⁻¹ *ᵥ v = conj (star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v) := by
    calc _ = star ((A - z • 1)⁻¹ *ᵥ v) ⬝ᵥ v := by
          rw [← hA.conjTranspose_inv_sub_smul_one, star_mulVec, ← dotProduct_mulVec]
      _ = _ := star_dotProduct _ _
  rw [h3, Complex.conj_im, h1, Complex.conj_im] at h2
  exact mul_left_cancel₀ (neg_ne_zero.2 hz) (h2.symm.trans (neg_mul _ _).symm)

open scoped Matrix.Norms.L2Operator in
/-- **Operator bound** `‖R v‖² ≤ ‖v‖² / (Im z)²`. -/
theorem sum_norm_sq_inv_mulVec_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (v : n → ℂ) :
    ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) / z.im ^ 2 := by
  have h := (l2_opNorm_mulVec (A - z • 1)⁻¹ (WithLp.toLp 2 v)).trans
    (mul_le_mul_of_nonneg_right (hA.l2_opNorm_inv_sub_smul_one_le hz) (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa [div_eq_inv_mul] using h2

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

open scoped Matrix.Norms.L2Operator in
/-- **`|R_ij| ≤ 1/|Im z|`**. -/
theorem norm_inv_apply_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (i j : n) :
    ‖(A - z • 1)⁻¹ i j‖ ≤ |z.im|⁻¹ :=
  (norm_apply_le_l2_opNorm _ i j).trans (hA.l2_opNorm_inv_sub_smul_one_le hz)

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
  have hdet : IsUnit (A - z • 1).det :=
    (isUnit_iff_isUnit_det _).1 (hA.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hsum : ∑ i, ‖(A - z • 1)⁻¹ k i‖ ^ 2 = 0 := by
    rw [hA.sum_norm_inv_sub_smul_one_apply_sq hz, h, map_zero, zero_div]
  have hrow : ∀ i, (A - z • 1)⁻¹ k i = 0 := fun i => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hsum i
      (Finset.mem_univ i)
  have h1 := congrFun₂ ((A - z • 1).nonsing_inv_mul hdet) k k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp [hrow] at h1

/-- **The resolvent is normal**: its rows and its columns have the same norms. -/
theorem sum_norm_sq_inv_apply_row (hA : A.IsHermitian) (hz : z.im ≠ 0) (k : n) :
    ∑ i, ‖(A - z • 1)⁻¹ k i‖ ^ 2 = ∑ i, ‖(A - z • 1)⁻¹ i k‖ ^ 2 := by
  have h := hA.sum_norm_sq_inv_conj_mulVec hz (Pi.single k 1)
  have hcol : ∀ B : Matrix n n ℂ, B *ᵥ (Pi.single k 1 : n → ℂ) = fun i => B i k := fun B => by
    funext i
    simp
  simp only [hcol, ← hA.conjTranspose_inv_sub_smul_one, conjTranspose_apply, norm_star] at h
  exact h

/-- `Im ∑ᵢ wᵢ R_ii ≥ 0` for nonnegative weights and `Im z > 0`. -/
theorem im_sum_mul_inv_apply_nonneg (hA : A.IsHermitian) (hz : 0 < z.im) {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ (∑ i, (w i : ℂ) * (A - z • 1)⁻¹ i i).im := by
  rw [Complex.im_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.im_ofReal_mul]
  exact mul_nonneg (hw k) (hA.im_inv_sub_smul_one_apply_self_pos hz k).le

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
    hA.norm_inv_apply_le hz i i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Matrix.IsHermitian

namespace Matrix

/-- Changing one column of `X` moves the resolvent trace of `c X Xᴴ` by at most
`2 / |Im z|` for any real scale `c`. -/
theorem norm_trace_inv_smul_mul_conjTranspose_sub_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {z : ℂ} (hz : z.im ≠ 0) (c : ℝ) {X Y : Matrix m n ℂ} (j : n)
    (h : ∀ l ≠ j, X.col l = Y.col l) :
    ‖(((c : ℂ) • (X * Xᴴ) - z • 1)⁻¹).trace - (((c : ℂ) • (Y * Yᴴ) - z • 1)⁻¹).trace‖ ≤
      2 * |z.im|⁻¹ := by
  have hX := (isHermitian_mul_conjTranspose_self X).smul (Complex.conj_ofReal c)
  have hY := (isHermitian_mul_conjTranspose_self Y).smul (Complex.conj_ofReal c)
  have hrank : ((c : ℂ) • (X * Xᴴ) - (c : ℂ) • (Y * Yᴴ)).rank ≤ 2 := by
    rw [← smul_sub]
    by_cases hc : (c : ℂ) = 0
    · simp [hc]
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
    exact (rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le X Y).trans
      (Nat.mul_le_mul_left 2 (rank_sub_le_one_of_col_eq X Y j h))
  refine (hX.norm_trace_inv_sub_smul_one_sub_le_rank hY hz).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrank) (by positivity)

end Matrix

namespace Matrix.PosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

open scoped ComplexOrder in
/-- **`Im (z tr (A - z)⁻¹) ≥ 0`** for `A` positive semidefinite and `Im z > 0`: the resolvent
of a measure on `[0, ∞)`. Each diagonal entry is treated by
`LinearMap.IsSymmetric.im_mul_inner_sub_smul_self`, without the spectral theorem. -/
theorem im_mul_trace_inv_nonneg (hA : A.PosSemidef) (hz : 0 < z.im) :
    0 ≤ (z * ((A - z • 1)⁻¹).trace).im := by
  set G : Matrix n n ℂ := (A - z • 1)⁻¹ with hG
  have hdet : IsUnit (A - z • 1).det :=
    (isUnit_iff_isUnit_det _).1
    (hA.1.isUnit_sub_smul_one_of_im_ne_zero hz.ne')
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
  simp only [hsol, EuclideanSpace.inner_single_left, map_one, one_mul, hxk] at h
  rw [diag_apply, h]
  exact mul_nonneg hz.le ((isPositive_toEuclideanLin_iff.2 hA).re_inner_nonneg_left x)

end Matrix.PosSemidef
