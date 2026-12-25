/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzQuadratic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithm of a determinant

* `Matrix.IsHermitian.det_add_smul_one`: `det (A + c) = ∏ i, (μ i + c)` over the eigenvalues.
* `Matrix.PosDef.log_det_le_re_trace_sub_card`: `log det A ≤ tr A - n`.
* `Matrix.PosDef.log_det_sub_log_det_le`: the tangent inequality of the concave function
  `log det`, `log det B - log det A ≤ tr (A⁻¹ (B - A))`.
* `Matrix.lipschitzWith_log_det_smul_one_add_gram`: for real `M × N` matrices `X`, `c > 0` and
  `a ≥ 0`, the function `X ↦ log det (c + a X Xᵀ)` is `√(a M / c)`-Lipschitz for the Frobenius
  norm.
-/

@[expose] public section

open scoped NNReal ComplexOrder MatrixOrder

namespace Matrix

section RCLike

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A B : Matrix n n 𝕜}

/-- `det (A + c) = ∏ i, (μ i + c)`, where the `μ i` are the eigenvalues of the Hermitian
matrix `A`. -/
theorem IsHermitian.det_add_smul_one (hA : A.IsHermitian) (c : 𝕜) :
    (A + c • 1).det = ∏ i, ((hA.eigenvalues i : 𝕜) + c) := by
  have h := congrArg (Polynomial.eval (-c)) hA.charpoly_eq
  have hneg : scalar n (-c) - A = -(A + c • 1) := by
    rw [map_neg, scalar_apply, ← smul_one_eq_diagonal]
    abel
  have hprod : ∏ i, (-c - (hA.eigenvalues i : 𝕜))
      = ∏ i, -((hA.eigenvalues i : 𝕜) + c) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [eval_charpoly, hneg, det_neg, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [hprod, Finset.prod_neg, Finset.card_univ] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h

/-- `log det A ≤ tr A - n` for a positive definite matrix. -/
theorem PosDef.log_det_le_re_trace_sub_card (hA : A.PosDef) :
    Real.log (RCLike.re A.det) ≤ RCLike.re A.trace - Fintype.card n := by
  have hdet : A.det = ((∏ i, hA.1.eigenvalues i : ℝ) : 𝕜) := by
    rw [hA.1.det_eq_prod_eigenvalues]
    push_cast
    rfl
  have htr : A.trace = ((∑ i, hA.1.eigenvalues i : ℝ) : 𝕜) := by
    rw [hA.1.trace_eq_sum_eigenvalues]
    push_cast
    rfl
  rw [hdet, htr, RCLike.ofReal_re, RCLike.ofReal_re,
    Real.log_prod fun i _ => (hA.eigenvalues_pos i).ne']
  calc ∑ i, Real.log (hA.1.eigenvalues i) ≤ ∑ i, (hA.1.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i)
    _ = _ := by simp

/-- **The tangent inequality of `log det`**: `log det B - log det A ≤ tr (A⁻¹ (B - A))` for
positive definite `A`, `B`. -/
theorem PosDef.log_det_sub_log_det_le (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (RCLike.re B.det) - Real.log (RCLike.re A.det)
      ≤ RCLike.re (A⁻¹ * (B - A)).trace := by
  set C := CFC.sqrt A⁻¹ with hC
  have hCH : Cᴴ = C := (CFC.sqrt_nonneg A⁻¹).isSelfAdjoint.star_eq
  have hCC : C * C = A⁻¹ := CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hCunit : IsUnit C := by
    refine (Matrix.isUnit_iff_isUnit_det C).2 (isUnit_iff_ne_zero.2 fun h => ?_)
    exact hA.inv.det_pos.ne' (by rw [← hCC, det_mul, h, zero_mul])
  have hM : (C * B * Cᴴ).PosDef :=
    hB.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hCunit)
  have h := hM.log_det_le_re_trace_sub_card
  have hdet : (C * B * Cᴴ).det = B.det * (A⁻¹).det := by
    rw [hCH, ← hCC, det_mul, det_mul, det_mul]
    ring
  have htr : (C * B * Cᴴ).trace = (A⁻¹ * B).trace := by
    rw [hCH, trace_mul_cycle, hCC]
  have htr' : (A⁻¹ * (B - A)).trace = (A⁻¹ * B).trace - Fintype.card n := by
    rw [Matrix.mul_sub, nonsing_inv_mul A hdetA, trace_sub, trace_one]
  obtain ⟨hapos, haim⟩ := RCLike.pos_iff.1 hA.det_pos
  obtain ⟨hbpos, hbim⟩ := RCLike.pos_iff.1 hB.det_pos
  have ha : A.det = (RCLike.re A.det : 𝕜) := RCLike.ext (by simp) (by simpa using haim)
  have hinv : (A⁻¹).det = (((RCLike.re A.det)⁻¹ : ℝ) : 𝕜) := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', RCLike.ofReal_inv, ← ha]
  have hre : RCLike.re (C * B * Cᴴ).det = RCLike.re B.det * (RCLike.re A.det)⁻¹ := by
    rw [hdet, hinv, mul_comm B.det, RCLike.re_ofReal_mul, mul_comm]
  rw [hre, htr, Real.log_mul hbpos.ne' (inv_ne_zero hapos.ne'), Real.log_inv,
    ← sub_eq_add_neg] at h
  rwa [htr', map_sub, RCLike.natCast_re]

end RCLike

section Gram

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]

omit [Fintype m] in
/-- `c + a X Xᵀ` is positive definite for `c > 0` and `a ≥ 0`. -/
theorem posDef_smul_one_add_smul_mul_transpose [Finite m] {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (X : Matrix m k ℝ) : (c • (1 : Matrix m m ℝ) + a • (X * Xᵀ)).PosDef := by
  have := Fintype.ofFinite m
  refine (PosDef.one.smul hc).add_posSemidef (PosSemidef.smul ?_ ha)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose X

/-- The Frobenius part of the bound: `a ‖R X‖² ≤ M / (4 c)` for `R = (c + a X Xᵀ)⁻¹`. -/
private theorem mul_sum_sq_inv_mul_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (X : Matrix m k ℝ) :
    a * ∑ i, ∑ j, ((c • (1 : Matrix m m ℝ) + a • (X * Xᵀ))⁻¹ * X) i j ^ 2
      ≤ Fintype.card m / (4 * c) := by
  set A := c • (1 : Matrix m m ℝ) + a • (X * Xᵀ) with hA
  have hApd : A.PosDef := posDef_smul_one_add_smul_mul_transpose ha hc X
  set R := A⁻¹ with hR
  have hRsymm : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hApd.inv.1
  have hRA : R * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hApd.isUnit)
  have hfrob : ∀ (Y : Matrix m k ℝ), ∑ i, ∑ j, Y i j ^ 2 = (Y * Yᵀ).trace := fun Y => by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  have htr : a * ∑ i, ∑ j, (R * X) i j ^ 2 = R.trace - c * (R * R).trace := by
    have h : a • (R * X * (R * X)ᵀ) = R - c • (R * R) := by
      have hG : a • (X * Xᵀ) = A - c • 1 := by rw [hA]; abel
      have e : R * X * (R * X)ᵀ = R * (X * Xᵀ) * R := by
        rw [transpose_mul, hRsymm]
        simp only [Matrix.mul_assoc]
      rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, hG, Matrix.mul_sub, hRA, Matrix.mul_smul,
        Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hfrob, ← smul_eq_mul, ← trace_smul, h, trace_sub, trace_smul, smul_eq_mul]
  have hnonneg : 0 ≤ ((R - (2 * c)⁻¹ • 1) * (R - (2 * c)⁻¹ • 1)ᵀ).trace := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hexp : ((R - (2 * c)⁻¹ • 1) * (R - (2 * c)⁻¹ • 1)ᵀ).trace
      = (R * R).trace - c⁻¹ * R.trace + Fintype.card m / (4 * c ^ 2) := by
    rw [transpose_sub, transpose_smul, transpose_one, hRsymm]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, trace_sub, trace_smul, trace_one, smul_eq_mul]
    ring
  rw [htr]
  have := mul_nonneg hc.le (hexp ▸ hnonneg)
  have h' : c * ((R * R).trace - c⁻¹ * R.trace + Fintype.card m / (4 * c ^ 2))
      = c * (R * R).trace - R.trace + Fintype.card m / (4 * c) := by
    field_simp
  linarith

/-- The operator norm part of the bound: `c dᵀ R d ≤ dᵀ d` for `R = (c + a X Xᵀ)⁻¹`. -/
private theorem mul_dotProduct_inv_mulVec_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (X : Matrix m k ℝ) (d : m → ℝ) :
    c * (d ⬝ᵥ ((c • (1 : Matrix m m ℝ) + a • (X * Xᵀ))⁻¹ *ᵥ d)) ≤ d ⬝ᵥ d := by
  set A := c • (1 : Matrix m m ℝ) + a • (X * Xᵀ) with hA
  have hApd : A.PosDef := posDef_smul_one_add_smul_mul_transpose ha hc X
  set v := A⁻¹ *ᵥ d with hv
  set w := X *ᵥ (Xᵀ *ᵥ v) with hw
  have hd : d = c • v + a • w := by
    have : A *ᵥ v = d := by
      rw [hv, mulVec_mulVec,
        mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hApd.isUnit), one_mulVec]
    rw [← this, hA, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  have hvw : 0 ≤ v ⬝ᵥ w := by
    rw [hw, dotProduct_mulVec, ← mulVec_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : d ⬝ᵥ v = c * (v ⬝ᵥ v) + a * (v ⬝ᵥ w) := by
    rw [hd, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm w,
      smul_eq_mul, smul_eq_mul]
  have h2 : d ⬝ᵥ d = c ^ 2 * (v ⬝ᵥ v) + 2 * c * a * (v ⬝ᵥ w) + a ^ 2 * (w ⬝ᵥ w) := by
    rw [hd]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w v]
    ring
  rw [h1, h2]
  nlinarith [mul_nonneg (mul_nonneg hc.le ha) hvw, mul_nonneg (sq_nonneg a) hww]

omit [DecidableEq m] in
private theorem trace_mul_transpose_eq_sum (Y Z : Matrix m k ℝ) :
    (Y * Zᵀ).trace = ∑ p : m × k, Y p.1 p.2 * Z p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]

/-- The first order term of the tangent inequality, for a symmetric matrix `R`. -/
private theorem trace_mul_gram_add_sub_gram {R : Matrix m m ℝ} (hR : Rᵀ = R) (a c : ℝ)
    (X D : Matrix m k ℝ) :
    (R * (c • (1 : Matrix m m ℝ) + a • ((X + D) * (X + D)ᵀ) -
        (c • (1 : Matrix m m ℝ) + a • (X * Xᵀ)))).trace =
      a * (2 * (R * X * Dᵀ).trace + (R * D * Dᵀ).trace) := by
  have hcross : (R * (D * Xᵀ)).trace = (R * (X * Dᵀ)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul]
    rw [transpose_transpose, hR, trace_mul_comm]
  have h : a • ((X + D) * (X + D)ᵀ) - a • (X * Xᵀ) = a • (X * Dᵀ + D * Xᵀ + D * Dᵀ) := by
    rw [← smul_sub, transpose_add, Matrix.add_mul]
    rw [Matrix.mul_add, Matrix.mul_add]
    congr 1
    abel
  rw [add_sub_add_left_eq_sub, h, Matrix.mul_smul]
  rw [trace_smul, smul_eq_mul, Matrix.mul_add]
  rw [Matrix.mul_add, trace_add, trace_add]
  rw [hcross, Matrix.mul_assoc R X, Matrix.mul_assoc R D, two_mul]

/-- The cross term of the bound, by Cauchy–Schwarz and `mul_sum_sq_inv_mul_le`. -/
private theorem mul_trace_inv_mul_mul_transpose_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (X D : Matrix m k ℝ) :
    a * ((c • (1 : Matrix m m ℝ) + a • (X * Xᵀ))⁻¹ * X * Dᵀ).trace ≤
      √(a * Fintype.card m / c) / 2 * √(∑ p : m × k, D p.1 p.2 ^ 2) := by
  have hF := mul_sum_sq_inv_mul_le ha hc X
  set R := (c • (1 : Matrix m m ℝ) + a • (X * Xᵀ))⁻¹
  rw [trace_mul_transpose_eq_sum]
  refine (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) ha).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Fintype.sum_prod_type]
  set S := ∑ i, ∑ j, (R * X) i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, div_pow, Real.sq_sqrt hS, Real.sq_sqrt (by positivity)]
  calc a ^ 2 * S = a * (a * S) := by ring
    _ ≤ a * (Fintype.card m / (4 * c)) := mul_le_mul_of_nonneg_left hF ha
    _ = a * Fintype.card m / c / 2 ^ 2 := by ring

/-- The quadratic term of the bound, column by column from `mul_dotProduct_inv_mulVec_le`. -/
private theorem trace_inv_mul_mul_transpose_self_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (X D : Matrix m k ℝ) :
    ((c • (1 : Matrix m m ℝ) + a • (X * Xᵀ))⁻¹ * D * Dᵀ).trace ≤
      c⁻¹ * ∑ p : m × k, D p.1 p.2 ^ 2 := by
  have hcol : ((c • (1 : Matrix m m ℝ) + a • (X * Xᵀ))⁻¹ * D * Dᵀ).trace =
      ∑ j, D.col j ⬝ᵥ ((c • (1 : Matrix m m ℝ) + a • (X * Xᵀ))⁻¹ *ᵥ D.col j) := by
    rw [trace_mul_transpose_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  rw [hcol, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [le_inv_mul_iff₀ hc]
  refine (mul_dotProduct_inv_mulVec_le ha hc X (D.col j)).trans_eq ?_
  simp [dotProduct, sq]

/-- **`X ↦ log det (c + a X Xᵀ)` is `√(a M / c)`-Lipschitz** for the Frobenius norm on real
`M × N` matrices, `c > 0`, `a ≥ 0`. -/
theorem lipschitzWith_log_det_smul_one_add_gram {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    LipschitzWith (NNReal.sqrt (a * Fintype.card m / c).toNNReal)
      fun x : EuclideanSpace ℝ (m × k) =>
        Real.log (c • (1 : Matrix m m ℝ) + a • (Matrix.of (fun i j => x (i, j)) *
          (Matrix.of (fun i j => x (i, j)))ᵀ)).det := by
  refine LipschitzWith.of_sub_le_mul_norm_add_mul_sq (C := a / c) fun x y => ?_
  set X : Matrix m k ℝ := Matrix.of fun i j => x (i, j) with hX
  set D : Matrix m k ℝ := Matrix.of fun i j => (y - x) (i, j) with hD
  have hY : (Matrix.of fun i j => y (i, j)) = X + D := by
    ext i j
    simp [hX, hD]
  have hApd := posDef_smul_one_add_smul_mul_transpose ha hc X
  have htan := hApd.log_det_sub_log_det_le (posDef_smul_one_add_smul_mul_transpose ha hc (X + D))
  simp only [RCLike.re_to_real] at htan
  rw [trace_mul_gram_add_sub_gram
    (by rw [← conjTranspose_eq_transpose_of_trivial]; exact hApd.inv.1)] at htan
  have hnorm : ‖y - x‖ ^ 2 = ∑ p : m × k, D p.1 p.2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have h1 := mul_trace_inv_mul_mul_transpose_le ha hc X D
  have h2 := mul_le_mul_of_nonneg_left (trace_inv_mul_mul_transpose_self_le ha hc X D) ha
  rw [← hnorm] at h2
  rw [← hnorm, Real.sqrt_sq (norm_nonneg _)] at h1
  rw [hY, Real.coe_sqrt, Real.coe_toNNReal _ (by positivity)]
  rw [div_eq_mul_inv a c, mul_assoc a c⁻¹]
  linear_combination htan + 2 * h1 + h2

end Gram

end Matrix
