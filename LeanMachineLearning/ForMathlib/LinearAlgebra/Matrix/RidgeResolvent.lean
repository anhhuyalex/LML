/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDotProduct
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LogDet
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.PosSemidef
public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# The ridge resolvent of a positive semidefinite matrix

Facts on `G = (M + λ)⁻¹` for a real positive semidefinite matrix `M` and `λ > 0`: bounds in the
`ℓ²` operator norm, the effect of a rank-one perturbation of `M`, and the trace
`tr (M (M + ν)⁻¹)` with the self-consistent equation it enters.

## Main results

* `Matrix.abs_trace_inv_add_mul_sub_le`, `Matrix.abs_log_det_add_sub_sub_trace_le`: the second
  order remainders of `tr ((A + H)⁻¹ G)` and `log det`.

* `Matrix.abs_dotProduct_mulVec_le`, `Matrix.abs_trace_mul_le`: bounds by operator norms.
* `Matrix.posSemidef_smul_sum_vecMulVec`, `Matrix.continuous_inv_add_smul_one`: the sample
  covariance form is positive semidefinite and its resolvent is continuous.
* `Matrix.PosSemidef.l2_opNorm_inv_add_smul_one_le`: `‖(M + λ)⁻¹‖ ≤ λ⁻¹`.
* `Matrix.PosSemidef.inv_add_smul_vecMulVec_mulVec`: the leave-one-out identity
  `(M + c x xᵀ + λ)⁻¹ x = (1 + c xᵀ G x)⁻¹ G x`.
* `Matrix.PosSemidef.abs_trace_mul_inv_sub_le`: a rank-one perturbation moves `tr (C (M + λ)⁻¹)`
  by at most `‖C‖ / λ`, whatever the dimension.
* `Matrix.PosSemidef.trace_mul_inv_add_smul_one`: `tr (M (M + ν)⁻¹) = ∑ᵢ sᵢ / (sᵢ + ν)` over the
  eigenvalues `sᵢ`.
* `Matrix.PosSemidef.trace_mul_inv_sub_trace_mul_inv`: the trace identity comparing the resolvent
  of `c ∑ᵢ xᵢ xᵢᵀ` with that of `b M`.
* `Matrix.PosSemidef.abs_trace_mul_inv_sub_div_mul_trace_le`: stability of the self-consistent
  equation.
* `Matrix.PosSemidef.existsUnique_ridge_selfConsistent`: for `n, λ > 0` there is exactly one
  `ν > 0` with `ν - λ = ν tr (M (M + ν)⁻¹) / n`.
* `Matrix.inv_one_add_smul_transpose_mul_self`: `(1 + β Aᵀ A)⁻¹` through `A Aᵀ`.
* `Matrix.inv_smul_inv_add_transpose_mul_self_mul_transpose`: anisotropic ridge is isotropic ridge
  after whitening.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A bilinear form is bounded by the `ℓ²` operator norm of its matrix. -/
theorem abs_dotProduct_mulVec_le (C : Matrix d d ℝ) (u v : d → ℝ) :
    |u ⬝ᵥ (C *ᵥ v)| ≤ ‖C‖ * (√(u ⬝ᵥ u) * √(v ⬝ᵥ v)) := by
  have hn (w : d → ℝ) : ‖WithLp.toLp 2 w‖ = √(w ⬝ᵥ w) := by
    simp [EuclideanSpace.norm_eq, dotProduct, sq]
  have h := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 (C *ᵥ v))
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at h
  refine h.trans ?_
  have hC := C.l2_opNorm_mulVec (WithLp.toLp 2 v)
  rw [hn u, ← hn v, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hC (Real.sqrt_nonneg _)

/-- The squared Frobenius norm is at most the dimension times the squared operator norm. -/
theorem sum_sq_apply_le_card_mul_sq_norm (C : Matrix d d ℝ) :
    ∑ i, ∑ j, C i j ^ 2 ≤ Fintype.card d * ‖C‖ ^ 2 := by
  have h (j : d) : ∑ i, C i j ^ 2 ≤ ‖C‖ ^ 2 := by
    have h1 := (le_abs_self _).trans
      (abs_dotProduct_mulVec_le C (fun i => C i j) (Pi.single j 1))
    have e : (fun i => C i j) ⬝ᵥ (C *ᵥ Pi.single j 1) = ∑ i, C i j ^ 2 := by
      simp [dotProduct, sq]
    have e' : (fun i => C i j) ⬝ᵥ (fun i => C i j) = ∑ i, C i j ^ 2 := by
      simp [dotProduct, sq]
    rw [e, e', single_one_dotProduct] at h1
    rw [Pi.single_eq_same, Real.sqrt_one, mul_one] at h1
    have h0 : 0 ≤ ∑ i, C i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (∑ i, C i j ^ 2), norm_nonneg C]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => h j

/-- A symmetric matrix of operator norm at most `c` is at most `c`. -/
theorem posSemidef_smul_one_sub_of_norm_le {C : Matrix d d ℝ} (hC : C.IsHermitian) {c : ℝ}
    (h : ‖C‖ ≤ c) : (c • (1 : Matrix d d ℝ) - C).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_one.smul (IsSelfAdjoint.all c)).sub hC) fun x => ?_
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 := (le_abs_self _).trans (abs_dotProduct_mulVec_le C x x)
  rw [Real.mul_self_sqrt hx] at h1
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact h1.trans (mul_le_mul_of_nonneg_right h hx)

/-- The trace of a matrix is at most the dimension times its `ℓ²` operator norm. -/
theorem abs_trace_le (C : Matrix d d ℝ) : |C.trace| ≤ Fintype.card d * ‖C‖ := by
  have h (i : d) : |C i i| ≤ ‖C‖ := by
    simpa using abs_dotProduct_mulVec_le C (Pi.single i 1) (Pi.single i 1)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i

/-- The trace of a product is at most the dimension times the operator norms. -/
theorem abs_trace_mul_le (C D : Matrix d d ℝ) :
    |(C * D).trace| ≤ Fintype.card d * (‖C‖ * ‖D‖) :=
  (abs_trace_le _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _))

/-- A trace divided by the dimension is bounded by the operator norms. -/
theorem abs_trace_mul_div_card_le {A X : Matrix d d ℝ} {a x : ℝ} (ha : ‖A‖ ≤ a) (hX : ‖X‖ ≤ x) :
    |(A * X).trace / Fintype.card d| ≤ a * x := by
  have h0 : 0 ≤ a * x := mul_nonneg ((norm_nonneg _).trans ha) ((norm_nonneg _).trans hX)
  rw [abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) h0 ?_
  rw [mul_comm (a * x)]
  exact (abs_trace_mul_le A X).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hX (norm_nonneg _) ((norm_nonneg _).trans ha)) (Nat.cast_nonneg _))

/-- A nonnegative multiple of a sum of outer products `xᵢ xᵢᵀ` is positive semidefinite. -/
theorem posSemidef_smul_sum_vecMulVec {d ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (x : ι → d → ℝ) : (c • ∑ i, vecMulVec (x i) (x i)).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun i _ => ?_) hc
  simpa using posSemidef_vecMulVec_self_star (x i)

/-- The ridge resolvent of a positive semidefinite matrix depends continuously on the matrix. -/
theorem continuous_inv_add_smul_one {X : Type*} [TopologicalSpace X] {M : X → Matrix d d ℝ}
    {lam : ℝ} (hM : Continuous M) (hpsd : ∀ x, (M x).PosSemidef) (hlam : 0 < lam) :
    Continuous fun x => (M x + lam • (1 : Matrix d d ℝ))⁻¹ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hH : Continuous fun x => M x + lam • (1 : Matrix d d ℝ) := by fun_prop
  have hu := ((hpsd x).posDef_add_smul_one hlam).isUnit
  have hdet := ((isUnit_iff_isUnit_det _).1 hu).ne_zero
  refine (continuousAt_matrix_inv _ ?_).comp (f := fun x => M x + lam • 1) hH.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hdet

/-- `tr (M (M + ν)⁻¹) = dim - ν tr ((M + ν)⁻¹)` when `M + ν` is invertible. -/
theorem trace_mul_inv_add_smul_one_eq_card_sub {R : Type*} [CommRing R] {M : Matrix d d R} {ν : R}
    (h : IsUnit (M + ν • 1).det) :
    (M * (M + ν • 1)⁻¹).trace = Fintype.card d - ν * ((M + ν • 1)⁻¹).trace := by
  have h' := congrArg trace (mul_nonsing_inv _ h)
  rw [Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul] at h'
  rw [trace_smul, smul_eq_mul, trace_one] at h'
  exact eq_sub_of_add_eq h'

/-- **The second order remainder of `tr ((A + H)⁻¹ G)`**. -/
theorem abs_trace_inv_add_mul_sub_le {A H G : Matrix d d ℝ} (hA : IsUnit A)
    (hB : IsUnit (A + H)) :
    |((A + H)⁻¹ * G).trace - (A⁻¹ * G).trace + (A⁻¹ * H * A⁻¹ * G).trace| ≤
      Fintype.card d * (‖A⁻¹‖ ^ 2 * ‖(A + H)⁻¹‖) * ‖H‖ ^ 2 * ‖G‖ := by
  have h1 : A⁻¹ - (A + H)⁻¹ = A⁻¹ * H * (A + H)⁻¹ := by
    rw [inv_sub_inv (iff_of_true hA hB), add_sub_cancel_left]
  have h2 : (A + H)⁻¹ - A⁻¹ + A⁻¹ * H * A⁻¹ = A⁻¹ * H * A⁻¹ * H * (A + H)⁻¹ := by
    have h3 : A⁻¹ * H * A⁻¹ * H * (A + H)⁻¹ = A⁻¹ * H * (A⁻¹ - (A + H)⁻¹) := by
      rw [h1]
      simp only [Matrix.mul_assoc]
    rw [h3, Matrix.mul_sub, ← h1]
    abel
  rw [← trace_sub, ← Matrix.sub_mul, ← trace_add]
  rw [← Matrix.add_mul, h2]
  refine (abs_trace_le _).trans ?_
  have h : ‖A⁻¹ * H * A⁻¹ * H * (A + H)⁻¹ * G‖ ≤
      ‖A⁻¹‖ * ‖H‖ * ‖A⁻¹‖ * ‖H‖ * ‖(A + H)⁻¹‖ * ‖G‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact norm_mul_le _ _
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

/-- **The second order remainder of `log det`** at positive definite matrices. -/
theorem abs_log_det_add_sub_sub_trace_le {A H : Matrix d d ℝ} (hA : A.PosDef)
    (hB : (A + H).PosDef) :
    |Real.log (A + H).det - Real.log A.det - (A⁻¹ * H).trace| ≤
      Fintype.card d * (‖A⁻¹‖ * ‖(A + H)⁻¹‖) * ‖H‖ ^ 2 := by
  have h1 := hA.log_det_sub_log_det_le hB
  have h2 := hB.log_det_sub_log_det_le hA
  simp only [RCLike.re_to_real, add_sub_cancel_left] at h1
  rw [show A - (A + H) = -H by abel, Matrix.mul_neg, trace_neg] at h2
  simp only [RCLike.re_to_real] at h2
  have hres : A⁻¹ - (A + H)⁻¹ = A⁻¹ * H * (A + H)⁻¹ := by
    rw [inv_sub_inv (iff_of_true hA.isUnit hB.isUnit), add_sub_cancel_left]
  have h3 : (A⁻¹ * H).trace - ((A + H)⁻¹ * H).trace = (A⁻¹ * H * (A + H)⁻¹ * H).trace := by
    rw [← trace_sub, ← Matrix.sub_mul, hres]
  have h4 : |(A⁻¹ * H * (A + H)⁻¹ * H).trace| ≤
      Fintype.card d * (‖A⁻¹‖ * ‖(A + H)⁻¹‖) * ‖H‖ ^ 2 := by
    have h : ‖A⁻¹ * H * (A + H)⁻¹ * H‖ ≤ ‖A⁻¹‖ * ‖H‖ * ‖(A + H)⁻¹‖ * ‖H‖ := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact norm_mul_le _ _
    exact (abs_trace_le _).trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq
      (by ring))
  have h5 := (abs_le.1 h4).2
  have h0 : 0 ≤ Fintype.card d * (‖A⁻¹‖ * ‖(A + H)⁻¹‖) * ‖H‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **An anisotropic ridge is an isotropic ridge in whitened coordinates**: with the penalty
`lam ‖C⁻¹ v‖²` on a design `M`, the solution is `C` times the solution of the plain ridge on the
design `M C`. -/
theorem inv_smul_inv_add_transpose_mul_self_mul_transpose {R n p : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype p] {C : Matrix n n R} (hC : IsUnit C.det) (M : Matrix p n R)
    (lam : R) :
    (lam • (C * C.transpose)⁻¹ + M.transpose * M)⁻¹ * M.transpose =
      C * (lam • 1 + (M * C).transpose * (M * C))⁻¹ * (M * C).transpose := by
  have hCt : IsUnit C.transpose.det := by rwa [det_transpose]
  have h : lam • (C * C.transpose)⁻¹ + M.transpose * M =
      C.transpose⁻¹ * (lam • 1 + (M * C).transpose * (M * C)) * C⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_inv_rev, Matrix.mul_smul]
    rw [Matrix.mul_one, Matrix.smul_mul, transpose_mul]
    simp only [Matrix.mul_assoc, mul_nonsing_inv C hC, Matrix.mul_one,
      nonsing_inv_mul_cancel_left C.transpose _ hCt]
  rw [h, mul_inv_rev, mul_inv_rev]
  rw [nonsing_inv_nonsing_inv C hC, nonsing_inv_nonsing_inv _ hCt, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **The push-through form of a ridge resolvent**:
`(1 + β Aᵀ A)⁻¹ = 1 - Aᵀ (β⁻¹ + A Aᵀ)⁻¹ A`. -/
theorem inv_one_add_smul_transpose_mul_self {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix p n ℝ) {β : ℝ} (hβ : 0 < β) :
    (1 + β • (A.transpose * A))⁻¹ =
      1 - A.transpose * (β⁻¹ • 1 + A * A.transpose)⁻¹ * A := by
  set W := (β⁻¹ • 1 + A * A.transpose)⁻¹ with hW
  have hpd : (β⁻¹ • 1 + A * A.transpose : Matrix p p ℝ).PosDef :=
    (PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef
      (by simpa using posSemidef_self_mul_conjTranspose A)
  have h : (β⁻¹ • 1 + A * A.transpose) * W = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hpd.isUnit)
  have h' : β • (A * A.transpose * W) = β • 1 - W := by
    rw [← h, Matrix.add_mul, smul_add, Matrix.smul_mul]
    rw [Matrix.one_mul, smul_inv_smul₀ hβ.ne', add_sub_cancel_left]
  refine inv_eq_right_inv ?_
  have e : β • (A.transpose * A) * (A.transpose * W * A) =
      A.transpose * (β • (A * A.transpose * W)) * A := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  rw [e, h', Matrix.mul_sub, Matrix.sub_mul]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  abel

/-- The trace of the identity times its resolvent, `tr (1 (1 + ν)⁻¹) = dim / (1 + ν)`. -/
theorem trace_one_mul_inv_one_add_smul_one {ν : ℝ} (hν : 1 + ν ≠ 0) :
    ((1 : Matrix d d ℝ) * (1 + ν • 1)⁻¹).trace = Fintype.card d / (1 + ν) := by
  have hinv : ((1 : Matrix d d ℝ) + ν • 1)⁻¹ = (1 + ν)⁻¹ • 1 := by
    refine inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.mul_one, show (1 : Matrix d d ℝ) + ν • 1 = (1 + ν) • 1 by
      rw [add_smul, one_smul], smul_smul, inv_mul_cancel₀ hν, one_smul]
  rw [Matrix.one_mul, hinv, trace_smul, trace_one, smul_eq_mul, inv_mul_eq_div]

namespace PosSemidef

variable {M : Matrix d d ℝ} {lam : ℝ}

theorem isUnit_add_smul_one (hM : M.PosSemidef) (hlam : 0 < lam) : IsUnit (M + lam • 1) :=
  (hM.posDef_add_smul_one hlam).isUnit

theorem transpose_inv_add_smul_one (hM : M.PosSemidef) (hlam : 0 < lam) :
    ((M + lam • 1)⁻¹)ᵀ = (M + lam • 1)⁻¹ := by
  simpa using (hM.posDef_add_smul_one hlam).inv.isHermitian.eq

/-- The quadratic form of the resolvent dominates `λ` times the squared norm of its image. -/
theorem mul_dotProduct_inv_mulVec_le (hM : M.PosSemidef) (hlam : 0 < lam) (v : d → ℝ) :
    lam * (((M + lam • 1)⁻¹ *ᵥ v) ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ v)) ≤
      v ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ v) := by
  set w := (M + lam • 1)⁻¹ *ᵥ v with hw
  have hv : (M + lam • 1) *ᵥ w = v := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).1 (hM.isUnit_add_smul_one hlam)), one_mulVec]
  have h := hM.dotProduct_mulVec_nonneg w
  rw [star_trivial] at h
  conv_rhs => rw [← hv, dotProduct_comm, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith

theorem dotProduct_inv_mulVec_nonneg (hM : M.PosSemidef) (hlam : 0 < lam) (v : d → ℝ) :
    0 ≤ v ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ v) := by
  refine le_trans (mul_nonneg hlam.le ?_) (hM.mul_dotProduct_inv_mulVec_le hlam v)
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- **The resolvent bound** `‖(M + λ)⁻¹‖ ≤ λ⁻¹`. -/
theorem l2_opNorm_inv_add_smul_one_le (hM : M.PosSemidef) (hlam : 0 < lam) :
    ‖(M + lam • 1)⁻¹‖ ≤ lam⁻¹ := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hlam.le) fun v => ?_
  set w := toEuclideanCLM (𝕜 := ℝ) (M + lam • 1)⁻¹ v with hw
  have hwof : w.ofLp = (M + lam • 1)⁻¹ *ᵥ v.ofLp := by rw [hw, ofLp_toEuclideanCLM]
  have h := hM.mul_dotProduct_inv_mulVec_le hlam v.ofLp
  rw [← hwof] at h
  have h1 : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  have h2 : v.ofLp ⬝ᵥ w.ofLp ≤ ‖v‖ * ‖w‖ := by
    refine le_trans ?_ (real_inner_le_norm v w)
    rw [EuclideanSpace.real_inner_eq_dotProduct]
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  rw [inv_mul_eq_div, le_div_iff₀ hlam]
  refine le_of_mul_le_mul_right ?_ h0
  linear_combination h + h2 + lam * h1

variable {c : ℝ}

/-- **The leave-one-out identity**: adding `c x xᵀ` to `M` divides the resolvent applied to `x`
by `1 + c xᵀ (M + λ)⁻¹ x`. -/
theorem inv_add_smul_vecMulVec (hM : M.PosSemidef) (hlam : 0 < lam) (hc : 0 ≤ c) (x : d → ℝ) :
    (M + c • vecMulVec x x + lam • 1)⁻¹ = (M + lam • 1)⁻¹ -
      (c / (1 + c * (x ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ x)))) •
        vecMulVec ((M + lam • 1)⁻¹ *ᵥ x) ((M + lam • 1)⁻¹ *ᵥ x) := by
  have hq : 0 < 1 + c * (x ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ x)) := by
    have := mul_nonneg hc (hM.dotProduct_inv_mulVec_nonneg hlam x)
    linarith
  have hd : 1 + x ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ (c • x)) =
      1 + c * (x ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ x)) := by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hx : x ᵥ* (M + lam • 1)⁻¹ = (M + lam • 1)⁻¹ *ᵥ x := by
    rw [← mulVec_transpose, hM.transpose_inv_add_smul_one hlam]
  rw [add_right_comm, ← smul_vecMulVec,
    inv_add_vecMulVec _ (hM.isUnit_add_smul_one hlam) _ _     (hd ▸ isUnit_iff_ne_zero.2 hq.ne'),
    hd]
  rw [hx, mulVec_smul, smul_vecMulVec, smul_smul]
  rw [Ring.inverse_eq_inv', inv_mul_eq_div]

theorem inv_add_smul_vecMulVec_mulVec (hM : M.PosSemidef) (hlam : 0 < lam) (hc : 0 ≤ c)
    (x : d → ℝ) :
    (M + c • vecMulVec x x + lam • 1)⁻¹ *ᵥ x =
      (1 + c * (x ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ x)))⁻¹ • ((M + lam • 1)⁻¹ *ᵥ x) := by
  have hq : 0 < 1 + c * (x ⬝ᵥ ((M + lam • 1)⁻¹ *ᵥ x)) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (hM.dotProduct_inv_mulVec_nonneg hlam x))
  have h := Matrix.inv_add_vecMulVec_mulVec (hM.isUnit_add_smul_one hlam) x (c • x)
  rwa [vecMulVec_smul, smul_dotProduct, smul_eq_mul, Ring.inverse_eq_inv', add_right_comm] at h

/-- **A rank-one perturbation moves `tr (C (M + λ)⁻¹)` by at most `‖C‖ / λ`.** -/
theorem abs_trace_mul_inv_sub_le (hM : M.PosSemidef) (hlam : 0 < lam) (hc : 0 ≤ c)
    (C : Matrix d d ℝ) (x : d → ℝ) :
    |(C * (M + c • vecMulVec x x + lam • 1)⁻¹).trace - (C * (M + lam • 1)⁻¹).trace| ≤
      ‖C‖ / lam := by
  set w := (M + lam • 1)⁻¹ *ᵥ x with hw
  set q := x ⬝ᵥ w with hqdef
  have hq0 : 0 ≤ q := hM.dotProduct_inv_mulVec_nonneg hlam x
  have hq : 0 < 1 + c * q := by
    have := mul_nonneg hc hq0
    linarith
  have hww : lam * (w ⬝ᵥ w) ≤ q := hM.mul_dotProduct_inv_mulVec_le hlam x
  have hww0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have htr : (C * vecMulVec w w).trace = w ⬝ᵥ (C *ᵥ w) := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [hM.inv_add_smul_vecMulVec hlam hc, ← hw, ← hqdef, Matrix.mul_sub]
  rw [trace_sub, Matrix.mul_smul, trace_smul, htr]
  rw [sub_sub_cancel_left, abs_neg, smul_eq_mul, abs_mul]
  rw [abs_of_nonneg (div_nonneg hc hq.le)]
  have h := abs_dotProduct_mulVec_le C w w
  rw [Real.mul_self_sqrt hww0] at h
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hc hq.le)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hq hlam]
  have h1 : c * (lam * (w ⬝ᵥ w)) ≤ 1 + c * q :=
    (mul_le_mul_of_nonneg_left hww hc).trans (le_add_of_nonneg_left zero_le_one)
  linear_combination ‖C‖ * h1

/-- `tr (M (M + ν)⁻¹)` over the eigenvalues of `M`. -/
theorem trace_mul_inv_add_smul_one (hM : M.PosSemidef) {ν : ℝ} (hν : 0 < ν) :
    (M * (M + ν • 1)⁻¹).trace =
      ∑ i, hM.isHermitian.eigenvalues i / (hM.isHermitian.eigenvalues i + ν) :=
  hM.isHermitian.trace_mul_inv_add_smul_one fun i =>
    (add_pos_of_nonneg_of_pos (hM.eigenvalues_nonneg i) hν).ne'

/-- The traces of the powers of `M (M + ν)⁻¹` decrease with `ν > 0`. -/
theorem antitoneOn_trace_mul_inv_add_smul_one_pow (hM : M.PosSemidef) (j : ℕ) :
    AntitoneOn (fun ν : ℝ => ((M * (M + ν • 1)⁻¹) ^ j).trace) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have h0 := hM.eigenvalues_nonneg
  have e (u : ℝ) (hu : 0 < u) : ((M * (M + u • 1)⁻¹) ^ j).trace =
      ∑ i, (hM.isHermitian.eigenvalues i / (hM.isHermitian.eigenvalues i + u)) ^ j := by
    simpa using hM.isHermitian.trace_mul_inv_add_smul_one_pow
      (fun i => (add_pos_of_nonneg_of_pos (h0 i) hu).ne') j
  simp only [e a ha, e b hb]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := h0 i
  exact pow_le_pow_left₀ (div_nonneg h (add_nonneg h hb.le))
    (div_le_div_of_nonneg_left h (add_pos_of_nonneg_of_pos h ha) (by gcongr)) j

/-- `tr (M (M + ν)⁻¹)` decreases with `ν > 0`. -/
theorem antitoneOn_trace_mul_inv_add_smul_one (hM : M.PosSemidef) :
    AntitoneOn (fun ν : ℝ => (M * (M + ν • 1)⁻¹).trace) (Set.Ioi 0) := by
  simpa only [pow_one] using hM.antitoneOn_trace_mul_inv_add_smul_one_pow 1

/-- `t tr (T M T) = tr (M T) - tr ((M T) ^ 2)` for the resolvent `T = (M + t)⁻¹`. -/
theorem mul_trace_inv_mul_self_mul_inv (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    t * ((M + t • 1)⁻¹ * M * (M + t • 1)⁻¹).trace =
      (M * (M + t • 1)⁻¹).trace - ((M * (M + t • 1)⁻¹) ^ 2).trace := by
  set T := (M + t • 1)⁻¹ with hT
  have h1 : M * T + t • T = 1 := by
    have h : (M + t • 1) * T = 1 := mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).1 (hM.isUnit_add_smul_one ht))
    rwa [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  have h2 : M * T * (M * T) + t • (M * T * T) = M * T := by
    rw [← Matrix.mul_smul, ← Matrix.mul_add, h1, Matrix.mul_one]
  have h3 := congrArg Matrix.trace h2
  rw [trace_add, trace_smul, smul_eq_mul] at h3
  rw [sq, Matrix.mul_assoc, trace_mul_comm]
  linear_combination h3

/-- `ν tr (M (M + ν)⁻¹)` increases with `ν > 0`. -/
theorem monotoneOn_mul_trace_mul_inv_add_smul_one (hM : M.PosSemidef) :
    MonotoneOn (fun ν : ℝ => ν * (M * (M + ν • 1)⁻¹).trace) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  simp only [hM.trace_mul_inv_add_smul_one ha, hM.trace_mul_inv_add_smul_one hb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hM.eigenvalues_nonneg i
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (add_pos_of_nonneg_of_pos h ha)
    (add_pos_of_nonneg_of_pos h hb)]
  nlinarith [mul_le_mul_of_nonneg_left hab (mul_nonneg h h)]

/-- For `M ≥ 0` the part `t (M + t)⁻¹` of the identity that ridge shrinkage misses is
`1 - M (M + t)⁻¹`, a symmetric contraction. -/
theorem smul_inv_add_smul_one_facts (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    t • (M + t • 1)⁻¹ = 1 - M * (M + t • 1)⁻¹ ∧ (t • (M + t • 1)⁻¹)ᵀ = t • (M + t • 1)⁻¹ ∧
      ‖t • (M + t • 1)⁻¹‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (M + t • 1) * (M + t • 1)⁻¹ = 1 := mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).1 (hM.isUnit_add_smul_one ht))
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
    exact eq_sub_of_add_eq' h
  · rw [transpose_smul, hM.transpose_inv_add_smul_one ht]
  · rw [norm_smul, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (hM.l2_opNorm_inv_add_smul_one_le ht) ht.le).trans_eq ?_
    exact mul_inv_cancel₀ ht.ne'

/-- `M (M + t)⁻¹` is a contraction for `M ≥ 0`. -/
theorem norm_mul_inv_add_smul_one_le_one (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ‖M * (M + t • 1)⁻¹‖ ≤ 1 := by
  have e : M * (M + t • 1)⁻¹ = 1 - t • (M + t • 1)⁻¹ := by
    rw [(hM.smul_inv_add_smul_one_facts ht).1, sub_sub_cancel]
  rw [e, cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  set w := toEuclideanCLM (𝕜 := ℝ) (M + t • 1)⁻¹ v with hw
  have hwof : w.ofLp = (M + t • 1)⁻¹ *ᵥ v.ofLp := by rw [hw, ofLp_toEuclideanCLM]
  have h := hM.mul_dotProduct_inv_mulVec_le ht v.ofLp
  rw [← hwof] at h
  have h1 : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  have h2 : inner ℝ v w = v.ofLp ⬝ᵥ w.ofLp := by
    rw [EuclideanSpace.real_inner_eq_dotProduct]
  have happ : toEuclideanCLM (𝕜 := ℝ) (1 - t • (M + t • 1)⁻¹) v = v - t • w := by
    rw [map_sub, map_one, map_smul, hw]
    rfl
  rw [one_mul, happ, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right, mul_pow, h1, h2]
  have hww : 0 ≤ w.ofLp ⬝ᵥ w.ofLp := h1 ▸ sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h ht.le, mul_nonneg ht.le (mul_nonneg ht.le hww)]

/-- A positive semidefinite matrix commutes with its resolvent. -/
theorem inv_add_smul_one_mul_comm (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (M + t • 1)⁻¹ * M = M * (M + t • 1)⁻¹ := by
  have hu := (isUnit_iff_isUnit_det _).1 (hM.isUnit_add_smul_one ht)
  have h1 := mul_nonsing_inv _ hu
  have h2 := nonsing_inv_mul _ hu
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h1
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h2
  exact add_right_cancel (h2.trans h1.symm)

/-- The squares of the shrinkage matrices `t (M + t)⁻¹` at two penalties are close. -/
theorem norm_smul_inv_add_smul_one_sq_sub_le (hM : M.PosSemidef) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) :
    ‖(t • (M + t • 1)⁻¹) ^ 2 - (s • (M + s • 1)⁻¹) ^ 2‖ ≤ 4 * |t - s| / s := by
  obtain ⟨et, -, nt⟩ := hM.smul_inv_add_smul_one_facts ht
  obtain ⟨es, -, ns⟩ := hM.smul_inv_add_smul_one_facts hs
  set R := t • (M + t • 1)⁻¹ with hR
  set R' := s • (M + s • 1)⁻¹ with hR'
  have hinv : (M + s • 1)⁻¹ - (M + t • 1)⁻¹ =
      (t - s) • ((M + t • 1)⁻¹ * (M + s • 1)⁻¹) := by
    have h := Matrix.inv_sub_inv (A := M + t • 1) (B := M + s • 1)
      (iff_of_true (hM.isUnit_add_smul_one ht) (hM.isUnit_add_smul_one hs))
    rw [← neg_sub, h, add_sub_add_left_eq_sub, ← sub_smul]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← neg_smul, neg_sub]
  have hdiff : R - R' = ((t - s) / s) • ((1 - R) * R') := by
    have h1R : 1 - R = M * (M + t • 1)⁻¹ := by rw [et, sub_sub_cancel]
    rw [h1R, hR', Matrix.mul_smul, smul_smul]
    rw [div_mul_cancel₀ _ hs.ne', ← hR', et, es]
    rw [sub_sub_sub_cancel_left, Matrix.mul_assoc, ← Matrix.mul_smul, ← hinv]
    rw [Matrix.mul_sub]
  have h1 : ‖1 - R‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rcases isEmpty_or_nonempty d with h | h
    · simp [Subsingleton.elim (1 : Matrix d d ℝ) 0, Subsingleton.elim R 0]
    · rw [norm_one]; linarith)
  have h2 : ‖R - R'‖ ≤ 2 * |t - s| / s := by
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul h1 ns (norm_nonneg _) zero_le_two)) (by positivity)).trans_eq ?_
    ring
  have e : R ^ 2 - R' ^ 2 = R * (R - R') + (R - R') * R' := by
    rw [sq, sq, Matrix.mul_sub]
    rw [Matrix.sub_mul, sub_add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have b1 := (norm_mul_le R (R - R')).trans (mul_le_of_le_one_left (norm_nonneg _) nt)
  have b2 := (norm_mul_le (R - R') R').trans (mul_le_of_le_one_right (norm_nonneg _) ns)
  refine (add_le_add (b1.trans h2) (b2.trans h2)).trans_eq ?_
  ring

/-- Changing the penalty of the bias `|κ (M + κ)⁻¹ θ|²` from `1` to `κ`. -/
theorem abs_ridge_bias_sub_le (hM : M.PosSemidef) {κ h : ℝ} (hκ : 0 < κ) (θ : d → ℝ)
    (hθ : θ ⬝ᵥ θ ≤ h) :
    |(κ • ((M + κ • 1)⁻¹ *ᵥ θ)) ⬝ᵥ (κ • ((M + κ • 1)⁻¹ *ᵥ θ)) -
      ((M + 1)⁻¹ *ᵥ θ) ⬝ᵥ ((M + 1)⁻¹ *ᵥ θ)| ≤ 4 * |κ - 1| * h := by
  have hsq {t : ℝ} (ht : 0 < t) : (t • ((M + t • 1)⁻¹ *ᵥ θ)) ⬝ᵥ (t • ((M + t • 1)⁻¹ *ᵥ θ)) =
      θ ⬝ᵥ (((t • (M + t • 1)⁻¹) ^ 2) *ᵥ θ) := by
    obtain ⟨-, hT, -⟩ := hM.smul_inv_add_smul_one_facts ht
    rw [← smul_mulVec, sq, ← mulVec_mulVec, dotProduct_mulVec θ, ← mulVec_transpose, hT]
  have h1 := hsq one_pos
  simp only [one_smul] at h1
  rw [hsq hκ, h1, ← dotProduct_sub, ← sub_mulVec]
  refine (abs_dotProduct_mulVec_le _ _ _).trans ?_
  have hθ0 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg (θ i)
  rw [Real.mul_self_sqrt hθ0]
  have h2 := hM.norm_smul_inv_add_smul_one_sq_sub_le hκ one_pos
  simp only [one_smul, div_one] at h2
  exact mul_le_mul h2 hθ hθ0 (by positivity)

/-- **The second trace between two difference quotients of the first.** For `M ≥ 0` and
`F ν = tr (M (M + ν)⁻¹)`, the trace of `(M (M + t)⁻¹) ^ 2` equals `F t + t F' t`; it lies between
the expressions obtained from difference quotients of `F` on either side of `t`. -/
theorem trace_sq_mul_inv_add_smul_one_mem (hM : M.PosSemidef) {a0 a1 t b0 b1 : ℝ} (h0 : 0 < a0)
    (h01 : a0 < a1) (ha : a1 ≤ t) (hb : t ≤ b0) (h23 : b0 < b1) :
    (M * (M + t • 1)⁻¹).trace - t * (((M * (M + a0 • 1)⁻¹).trace -
          (M * (M + a1 • 1)⁻¹).trace) / (a1 - a0)) ≤ ((M * (M + t • 1)⁻¹) ^ 2).trace ∧
      ((M * (M + t • 1)⁻¹) ^ 2).trace ≤ (M * (M + t • 1)⁻¹).trace -
        t * (((M * (M + b0 • 1)⁻¹).trace - (M * (M + b1 • 1)⁻¹).trace) / (b1 - b0)) := by
  have h1 : 0 < a1 := h0.trans h01
  have ht : 0 < t := h1.trans_le ha
  have h2 : 0 < b0 := ht.trans_le hb
  have h3 : 0 < b1 := h2.trans h23
  have hs := hM.eigenvalues_nonneg
  set s := hM.isHermitian.eigenvalues with hsdef
  have hsq : ((M * (M + t • 1)⁻¹) ^ 2).trace = ∑ i, (s i / (s i + t)) ^ 2 :=
    hM.isHermitian.trace_mul_inv_add_smul_one_pow
      (fun i => (add_pos_of_nonneg_of_pos (hs i) ht).ne') 2
  have hquot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
      ((M * (M + a • 1)⁻¹).trace - (M * (M + b • 1)⁻¹).trace) / (b - a) =
        ∑ i, s i / ((s i + a) * (s i + b)) := by
    rw [hM.trace_mul_inv_add_smul_one ha, hM.trace_mul_inv_add_smul_one hb,
      div_eq_iff (sub_pos.2 hab).ne']
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (add_pos_of_nonneg_of_pos (hs i) ha).ne'
    have := (add_pos_of_nonneg_of_pos (hs i) hb).ne'
    rw [← hsdef]
    field_simp
    ring
  have hmid : ((M * (M + t • 1)⁻¹) ^ 2).trace =
      (M * (M + t • 1)⁻¹).trace - t * ∑ i, s i / ((s i + t) * (s i + t)) := by
    rw [hsq, hM.trace_mul_inv_add_smul_one ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (add_pos_of_nonneg_of_pos (hs i) ht).ne'
    rw [← hsdef]
    field_simp
    ring
  have hmono {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbd : b ≤ d) :
      ∑ i, s i / ((s i + c) * (s i + d)) ≤ ∑ i, s i / ((s i + a) * (s i + b)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := hs i
    refine div_le_div_of_nonneg_left this
      (mul_pos (add_pos_of_nonneg_of_pos this ha) (add_pos_of_nonneg_of_pos this hb)) ?_
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hmid, hquot h0 h1 h01, hquot h2 h3 h23]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left (hmono h0 h1 (h01.le.trans ha) ha) ht.le) _,
    sub_le_sub_left (mul_le_mul_of_nonneg_left (hmono ht ht hb (hb.trans h23.le)) ht.le) _⟩

/-- The normalised trace of `M (M + ν)⁻¹` lies in `[0, 1]`. -/
theorem trace_mul_inv_add_smul_one_div_card_mem_Icc (hM : M.PosSemidef) {ν : ℝ} (hν : 0 < ν) :
    (M * (M + ν • 1)⁻¹).trace / Fintype.card d ∈ Set.Icc (0 : ℝ) 1 := by
  have h (i : d) : 0 ≤ hM.isHermitian.eigenvalues i / (hM.isHermitian.eigenvalues i + ν) ∧
      hM.isHermitian.eigenvalues i / (hM.isHermitian.eigenvalues i + ν) ≤ 1 :=
    ⟨div_nonneg (hM.eigenvalues_nonneg i) (add_nonneg (hM.eigenvalues_nonneg i) hν.le),
      div_le_one_of_le₀ (le_add_of_nonneg_right hν.le)
        (add_nonneg (hM.eigenvalues_nonneg i) hν.le)⟩
  rw [hM.trace_mul_inv_add_smul_one hν]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans (by simp)

/-- **The self-consistent equation of the deterministic equivalent** has exactly one positive
solution. -/
theorem existsUnique_ridge_selfConsistent (hM : M.PosSemidef) {n : ℝ} (hn : 0 < n)
    (hlam : 0 < lam) :
    ∃! ν : ℝ, 0 < ν ∧ ν - lam = ν * (M * (M + ν • 1)⁻¹).trace / n := by
  refine (existsUnique_congr fun ν => and_congr_right fun hν => ?_).1
    (MeasureTheory.existsUnique_tsum_div_add_add_div_eq hM.eigenvalues_nonneg
      (hasSum_fintype _).summable hn (mul_pos hn hlam))
  rw [tsum_fintype, hM.trace_mul_inv_add_smul_one hν]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- **The trace identity of the leave-one-out method.** With `H = c ∑ᵢ xᵢ xᵢᵀ + λ`,
`G = H⁻¹` and `T = (b M + λ)⁻¹`, the difference `tr (A T) - tr (A G)` is the sum over `i` of
`c xᵢᵀ T A G xᵢ`, minus `b tr (M T A G)`. -/
theorem trace_mul_inv_sub_trace_mul_inv {ι : Type*} [Fintype ι] (hM : M.PosSemidef)
    (hlam : 0 < lam) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (x : ι → d → ℝ) (A : Matrix d d ℝ) :
    (A * (b • M + lam • 1)⁻¹).trace - (A * (c • ∑ i, vecMulVec (x i) (x i) + lam • 1)⁻¹).trace =
      c * ∑ i, x i ⬝ᵥ (((b • M + lam • 1)⁻¹ * A) *ᵥ
          ((c • ∑ i, vecMulVec (x i) (x i) + lam • 1)⁻¹ *ᵥ x i)) -
        b * (M * ((b • M + lam • 1)⁻¹ * A) *
          (c • ∑ i, vecMulVec (x i) (x i) + lam • 1)⁻¹).trace := by
  set S := c • ∑ i, vecMulVec (x i) (x i) with hS
  have hSpsd : S.PosSemidef := posSemidef_smul_sum_vecMulVec hc x
  set G := (S + lam • 1)⁻¹ with hG
  set T := (b • M + lam • 1)⁻¹ with hT
  have hGH : G * (S + lam • 1) = 1 := nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).1 (hSpsd.isUnit_add_smul_one hlam))
  have hTT : (b • M + lam • 1) * T = 1 := mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 ((hM.smul hb).isUnit_add_smul_one hlam))
  have hres : T - G = G * (S - b • M) * T := by
    have h : G * (S - b • M) * T =
        G * (S + lam • 1) * T - G * ((b • M + lam • 1) * T) := by
      rw [← Matrix.mul_assoc G, ← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_add_right_eq_sub]
    rw [h, hGH, hTT]
    rw [Matrix.one_mul, Matrix.mul_one]
  have hone (y : d → ℝ) : (A * (G * vecMulVec y y * T)).trace = y ⬝ᵥ ((T * A) *ᵥ (G *ᵥ y)) := by
    have h : (A * (G * vecMulVec y y * T)).trace = (vecMulVec y y * (T * A * G)).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [h, vecMulVec_mul, trace_vecMulVec]
    rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec]
  have hcyc : (A * (G * M * T)).trace = (M * (T * A) * G).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hsum : (A * (G * S * T)).trace = c * ∑ i, x i ⬝ᵥ ((T * A) *ᵥ (G *ᵥ x i)) := by
    simp only [hS, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_sum,
      Matrix.sum_mul, trace_sum, hone]
  have hb' : (A * (G * (b • M) * T)).trace = b * (M * (T * A) * G).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [trace_smul, smul_eq_mul, hcyc]
  rw [← trace_sub, ← Matrix.mul_sub, hres]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub]
  rw [trace_sub, hsum, hb']

/-- The solution of the self-consistent equation is stable under perturbations of it. -/
private theorem abs_sub_le_of_selfConsistent (hM : M.PosSemidef) (hlam : 0 < lam) {n ν δ δs e : ℝ}
    (hn : 0 < n) (hν : 0 < ν) (hνeq : ν - lam = ν * (M * (M + ν • 1)⁻¹).trace / n) (hδ : 0 ≤ δ)
    (he : |δ - (M * ((1 + δ)⁻¹ • M + lam • 1)⁻¹).trace / n| ≤ e)
    (key : ∀ {t : ℝ}, 0 ≤ t → ((1 + t)⁻¹ • M + lam • 1)⁻¹ =
      (1 + t) • (M + (lam * (1 + t)) • 1)⁻¹)
    (hδs0 : 0 ≤ δs) (hνlam : lam * (1 + δs) = ν) : |δ - δs| ≤ (1 + δs) * e := by
  set g := fun x : ℝ => (M * (M + x • 1)⁻¹).trace / n with hg
  have h1 : (0 : ℝ) < 1 + δ := by linarith
  have h1s : (0 : ℝ) < 1 + δs := by linarith
  have hgs : g ν = δs / (1 + δs) := by
    have h : (M * (M + ν • 1)⁻¹).trace / n = (ν - lam) / ν := by
      rw [hνeq]
      field_simp
    rw [hg]
    dsimp only
    rw [h, ← hνlam]
    field_simp
    ring
  have hf : (M * ((1 + δ)⁻¹ • M + lam • 1)⁻¹).trace / n = (1 + δ) * g (lam * (1 + δ)) := by
    rw [key hδ, Matrix.mul_smul, trace_smul]
    rw [smul_eq_mul, mul_div_assoc]
  rw [hf] at he
  have hdiff : δ / (1 + δ) - δs / (1 + δs) = (δ - δs) / ((1 + δ) * (1 + δs)) := by
    field_simp
    ring
  have hanti : AntitoneOn g (Set.Ioi 0) := fun a ha b hb hab =>
    div_le_div_of_nonneg_right (hM.antitoneOn_trace_mul_inv_add_smul_one ha hb hab) hn.le
  have hmem : lam * (1 + δ) ∈ Set.Ioi (0 : ℝ) := mul_pos hlam h1
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  obtain ⟨heu, hel⟩ := And.symm (abs_le.1 he)
  have hself : δ / (1 + δ) * (1 + δ) = δ := div_mul_cancel₀ _ h1.ne'
  refine abs_le.2 ⟨?_, ?_⟩
  · rcases le_total δs δ with h | h
    · have := mul_nonneg h1s.le he0
      linarith
    have hge : g ν ≤ g (lam * (1 + δ)) := hanti hmem hν (hνlam ▸ by gcongr)
    rw [hgs] at hge
    have hle : -e / (1 + δ) ≤ (δ - δs) / ((1 + δ) * (1 + δs)) := by
      rw [← hdiff, div_le_iff₀ h1]
      linear_combination hel + mul_le_mul_of_nonneg_left hge h1.le + (-1 : ℝ) * hself
    rw [div_le_div_iff₀ h1 (mul_pos h1 h1s)] at hle
    exact le_of_mul_le_mul_right (by linear_combination hle) h1
  · rcases le_total δ δs with h | h
    · have := mul_nonneg h1s.le he0
      linarith
    have hge : g (lam * (1 + δ)) ≤ g ν := hanti hν hmem (hνlam ▸ by gcongr)
    rw [hgs] at hge
    have hle : (δ - δs) / ((1 + δ) * (1 + δs)) ≤ e / (1 + δ) := by
      rw [← hdiff, le_div_iff₀ h1]
      linear_combination heu + mul_le_mul_of_nonneg_left hge h1.le + (1 : ℝ) * hself
    rw [div_le_div_iff₀ (mul_pos h1 h1s) h1] at hle
    exact le_of_mul_le_mul_right (by linear_combination hle) h1

/-- The resolvent identity in the parameter `b = (1 + δ)⁻¹`, in trace against `A`. -/
private theorem abs_trace_mul_inv_sub_le_of_abs_sub_le (hM : M.PosSemidef) (hlam : 0 < lam)
    {δ δs e : ℝ} (hδ : 0 ≤ δ) (hδs : 0 ≤ δs) (h : |δ - δs| ≤ (1 + δs) * e) (A : Matrix d d ℝ) :
    |(A * ((1 + δ)⁻¹ • M + lam • 1)⁻¹).trace - (A * ((1 + δs)⁻¹ • M + lam • 1)⁻¹).trace| ≤
      Fintype.card d * (‖A‖ * ‖M‖ / lam ^ 2) * e := by
  have h1 : (0 : ℝ) < 1 + δ := by linarith
  have h1s : (0 : ℝ) < 1 + δs := by linarith
  have hb := hM.smul (inv_nonneg.2 h1.le)
  have hbs := hM.smul (inv_nonneg.2 h1s.le)
  set T := ((1 + δ)⁻¹ • M + lam • 1)⁻¹ with hT
  set Ts := ((1 + δs)⁻¹ • M + lam • 1)⁻¹ with hTs
  have hres : T - Ts = ((1 + δs)⁻¹ - (1 + δ)⁻¹) • (T * M * Ts) := by
    have hu := (isUnit_iff_isUnit_det _).1 (hb.isUnit_add_smul_one hlam)
    have hus := (isUnit_iff_isUnit_det _).1 (hbs.isUnit_add_smul_one hlam)
    have e : ((1 + δs)⁻¹ - (1 + δ)⁻¹) • M =
        ((1 + δs)⁻¹ • M + lam • 1) - ((1 + δ)⁻¹ • M + lam • 1) := by
      rw [sub_smul, add_sub_add_right_eq_sub]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, e, Matrix.mul_sub]
    rw [Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hus, Matrix.mul_one]
    rw [nonsing_inv_mul _ hu, Matrix.one_mul]
  have htr : |(A * (T * M * Ts)).trace| ≤ Fintype.card d * (‖A‖ * ‖M‖ / lam ^ 2) := by
    rw [show A * (T * M * Ts) = (A * T) * (M * Ts) by simp only [Matrix.mul_assoc]]
    refine (abs_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h2 : ‖A * T‖ ≤ ‖A‖ * lam⁻¹ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hb.l2_opNorm_inv_add_smul_one_le hlam) (norm_nonneg _))
    have h3 : ‖M * Ts‖ ≤ ‖M‖ * lam⁻¹ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hbs.l2_opNorm_inv_add_smul_one_le hlam) (norm_nonneg _))
    refine (mul_le_mul h2 h3 (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hlam.le))).trans_eq ?_
    field_simp
  have hcoef : |(1 + δs)⁻¹ - (1 + δ)⁻¹| ≤ e := by
    have e1 : (1 + δs)⁻¹ - (1 + δ)⁻¹ = (δ - δs) / ((1 + δs) * (1 + δ)) := by
      rw [eq_div_iff (mul_pos h1s h1).ne']
      field_simp
      ring
    have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) h1s
    rw [e1, abs_div, abs_of_pos (mul_pos h1s h1), div_le_iff₀ (mul_pos h1s h1)]
    refine h.trans ?_
    rw [mul_comm e]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h1s.le
      (le_add_of_nonneg_right hδ)) he0
  rw [← trace_sub, ← Matrix.mul_sub, hres, Matrix.mul_smul]
  rw [trace_smul, smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul htr hcoef (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (by positivity))

/-- **Stability of the self-consistent equation.** If `δ ≥ 0` solves `δ = tr (M (b M + λ)⁻¹) / n`
with `b = (1 + δ)⁻¹` up to an error `e`, and `ν` solves it exactly, then
`(b M + λ)⁻¹` is within `‖A‖ ‖M‖ e d / λ²` of `(ν / λ) (M + ν)⁻¹` in trace against `A`. -/
theorem abs_trace_mul_inv_sub_div_mul_trace_le (hM : M.PosSemidef) (hlam : 0 < lam) {n ν δ e : ℝ}
    (hn : 0 < n) (hν : 0 < ν) (hνeq : ν - lam = ν * (M * (M + ν • 1)⁻¹).trace / n) (hδ : 0 ≤ δ)
    (he : |δ - (M * ((1 + δ)⁻¹ • M + lam • 1)⁻¹).trace / n| ≤ e) (A : Matrix d d ℝ) :
    |(A * ((1 + δ)⁻¹ • M + lam • 1)⁻¹).trace - ν / lam * (A * (M + ν • 1)⁻¹).trace| ≤
      Fintype.card d * (‖A‖ * ‖M‖ / lam ^ 2) * e := by
  have key {t : ℝ} (ht : 0 ≤ t) : ((1 + t)⁻¹ • M + lam • 1)⁻¹ =
      (1 + t) • (M + (lam * (1 + t)) • 1)⁻¹ := by
    have h1 : (0 : ℝ) < 1 + t := by linarith
    refine inv_eq_right_inv ?_
    have e : (1 + t)⁻¹ • M + lam • (1 : Matrix d d ℝ) =
        (1 + t)⁻¹ • (M + (lam * (1 + t)) • 1) := by
      rw [smul_add, smul_smul, mul_comm lam, inv_mul_cancel_left₀ h1.ne']
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [inv_mul_cancel₀ h1.ne', one_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
        (hM.isUnit_add_smul_one (mul_pos hlam h1)))]
  set δs := ν / lam - 1 with hδs
  have hνlam : lam * (1 + δs) = ν := by
    rw [hδs, add_sub_cancel, mul_div_cancel₀ _ hlam.ne']
  have htr0 : 0 ≤ (M * (M + ν • 1)⁻¹).trace := by
    rw [hM.trace_mul_inv_add_smul_one hν]
    exact Finset.sum_nonneg fun i _ => div_nonneg (hM.eigenvalues_nonneg i)
      (add_nonneg (hM.eigenvalues_nonneg i) hν.le)
  have hδs0 : 0 ≤ δs := by
    rw [hδs, sub_nonneg, one_le_div hlam]
    have := div_nonneg (mul_nonneg hν.le htr0) hn.le
    linarith
  have hTs : ν / lam * (A * (M + ν • 1)⁻¹).trace =
      (A * ((1 + δs)⁻¹ • M + lam • 1)⁻¹).trace := by
    rw [key hδs0, hνlam, Matrix.mul_smul, trace_smul]
    rw [smul_eq_mul, hδs, add_sub_cancel]
  have hdist : |δ - δs| ≤ (1 + δs) * e :=
    hM.abs_sub_le_of_selfConsistent hlam hn hν hνeq hδ he key hδs0 hνlam
  rw [hTs]
  exact hM.abs_trace_mul_inv_sub_le_of_abs_sub_le hlam hδ hδs0 hdist A

/-- The ridge residual `λ (Q + λ)⁻¹ y` is no larger than `y` in any coordinate. -/
theorem abs_smul_inv_add_smul_one_mulVec_apply_le (hM : M.PosSemidef) (hlam : 0 < lam)
    (y : d → ℝ) (i : d) : |(lam • ((M + lam • 1)⁻¹ *ᵥ y)) i| ≤ √(y ⬝ᵥ y) := by
  set r := (M + lam • 1)⁻¹ *ᵥ y with hr
  have h : lam * (r ⬝ᵥ r) ≤ y ⬝ᵥ r := hM.mul_dotProduct_inv_mulVec_le hlam y
  have hsq : 0 ≤ (y - lam • r) ⬝ᵥ (y - lam • r) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have e : (y - lam • r) ⬝ᵥ (y - lam • r) =
      y ⬝ᵥ y - 2 * lam * (y ⬝ᵥ r) + lam ^ 2 * (r ⬝ᵥ r) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm r y]
    ring
  have h2 : lam ^ 2 * (r ⬝ᵥ r) ≤ y ⬝ᵥ y := by
    nlinarith [mul_le_mul_of_nonneg_left h hlam.le]
  have h3 : (lam • r) i ^ 2 ≤ y ⬝ᵥ y := by
    refine le_trans ?_ h2
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sq]
    exact Finset.single_le_sum (f := fun k => r k * r k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1 ?_
  rw [sq_abs, Real.sq_sqrt h0]
  exact h3

omit [Fintype d] [DecidableEq d] in
/-- An off-diagonal entry of a positive semidefinite matrix is at most the mean of the two
diagonal ones. -/
theorem abs_apply_le_add_div_two [Finite d] (hM : M.PosSemidef) (a b : d) :
    |M a b| ≤ (M a a + M b b) / 2 := by
  classical
  have := Fintype.ofFinite d
  have h : M a b * M a b ≤ M a a * M b b := by
    simpa [RCLike.normSq_apply] using Matrix.PosSemidef.normSq_le hM a b
  refine abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (M a a - M b b)]) ?_
  exact div_nonneg (add_nonneg hM.diag_nonneg hM.diag_nonneg) two_pos.le

omit [DecidableEq d] in
/-- The trace against a positive semidefinite matrix is at most the trace of that matrix times
the sum of the absolute values of the entries of the other. -/
theorem abs_trace_mul_le_sum_abs_mul_trace (hM : M.PosSemidef) (A : Matrix d d ℝ) :
    |(A * M).trace| ≤ (∑ i, ∑ j, |A i j|) * M.trace := by
  have hdiag (i : d) : M i i ≤ M.trace :=
    Finset.single_le_sum (f := fun k => M k k) (fun _ _ => hM.diag_nonneg) (Finset.mem_univ i)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  linarith only [hM.abs_apply_le_add_div_two j i, hdiag i, hdiag j]

/-- The spectral sums `tr F` and `tr F²` of `F = G (G + t)⁻¹`. -/
theorem trace_mul_inv_add_smul_one_sq_bounds {G : Matrix d d ℝ} (hG : G.PosSemidef) {t : ℝ}
    (ht : 0 < t) :
    0 ≤ ((G * (G + t • 1)⁻¹) ^ 2).trace ∧
      ((G * (G + t • 1)⁻¹) ^ 2).trace ≤ (G * (G + t • 1)⁻¹).trace ∧
      0 ≤ (Fintype.card d : ℝ) - 2 * (G * (G + t • 1)⁻¹).trace +
        ((G * (G + t • 1)⁻¹) ^ 2).trace := by
  have h0 := hG.eigenvalues_nonneg
  set x : d → ℝ := fun i => hG.isHermitian.eigenvalues i / (hG.isHermitian.eigenvalues i + t)
    with hx
  have e1 (j : ℕ) : ((G * (G + t • 1)⁻¹) ^ j).trace = ∑ i, x i ^ j := by
    simpa [hx] using hG.isHermitian.trace_mul_inv_add_smul_one_pow
      (fun i => (add_pos_of_nonneg_of_pos (h0 i) ht).ne') j
  have e2 : (G * (G + t • 1)⁻¹).trace = ∑ i, x i := by simpa only [pow_one] using e1 1
  have hx0 (i : d) : 0 ≤ x i := div_nonneg (h0 i) (add_nonneg (h0 i) ht.le)
  have hx1 (i : d) : x i ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right ht.le) (add_nonneg (h0 i) ht.le)
  rw [e1, e2]
  refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,
    Finset.sum_le_sum fun i _ => pow_le_of_le_one (hx0 i) (hx1 i) two_ne_zero, ?_⟩
  have h : (Fintype.card d : ℝ) - 2 * ∑ i, x i + ∑ i, x i ^ 2 = ∑ i, (1 - x i) ^ 2 := by
    simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact h ▸ Finset.sum_nonneg fun i _ => sq_nonneg _

/-- `F = G (G + t)⁻¹` is Lipschitz in `(G, t)` for `t ≥ λ`. -/
theorem norm_mul_inv_add_smul_one_sub_le {G H : Matrix d d ℝ} (hG : G.PosSemidef)
    (hH : H.PosSemidef) {lam t u : ℝ} (hlam : 0 < lam) (ht : lam ≤ t) (hu : lam ≤ u) :
    ‖(G * (G + t • 1)⁻¹) - (H * (H + u • 1)⁻¹)‖ ≤ (‖G - H‖ + 2 * |t - u|) / lam := by
  have ht0 := hlam.trans_le ht
  have hu0 := hlam.trans_le hu
  set R := (G + t • 1)⁻¹ with hR
  set Q := (H + u • 1)⁻¹ with hQ
  have eF : (G * (G + t • 1)⁻¹) - (H * (H + u • 1)⁻¹) = (u - t) • Q + t • (Q - R) := by
    rw [show (G * (G + t • 1)⁻¹) = 1 - t • R by rw [(hG.smul_inv_add_smul_one_facts ht0).1]; abel,
      show (H * (H + u • 1)⁻¹) = 1 - u • Q by rw [(hH.smul_inv_add_smul_one_facts hu0).1]; abel]
    module
  have hQR : Q - R = Q * (G - H + (t - u) • 1) * R := by
    rw [inv_sub_inv (iff_of_true (hH.isUnit_add_smul_one hu0) (hG.isUnit_add_smul_one ht0))]
    congr 2
    module
  have hQn : ‖Q‖ ≤ lam⁻¹ :=
    (hH.l2_opNorm_inv_add_smul_one_le hu0).trans (inv_anti₀ hlam hu)
  have htR : t * ‖R‖ ≤ 1 := by
    have h := (hG.smul_inv_add_smul_one_facts ht0).2.2
    rwa [norm_smul, Real.norm_of_nonneg ht0.le] at h
  have hX : ‖G - H + (t - u) • (1 : Matrix d d ℝ)‖ ≤ ‖G - H‖ + |t - u| := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) l2_opNorm_one_le
  have h2 : t * ‖Q - R‖ ≤ lam⁻¹ * (‖G - H‖ + |t - u|) := by
    rw [hQR]
    calc t * ‖Q * (G - H + (t - u) • 1) * R‖
        ≤ t * (‖Q‖ * ‖G - H + (t - u) • (1 : Matrix d d ℝ)‖ * ‖R‖) :=
          mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) ht0.le
      _ = ‖Q‖ * ‖G - H + (t - u) • (1 : Matrix d d ℝ)‖ * (t * ‖R‖) := by ring
      _ ≤ lam⁻¹ * (‖G - H‖ + |t - u|) * 1 := by gcongr
      _ = lam⁻¹ * (‖G - H‖ + |t - u|) := mul_one _
  rw [eF, div_eq_inv_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg ht0.le, abs_sub_comm u t]
  have h1 : |t - u| * ‖Q‖ ≤ |t - u| * lam⁻¹ := mul_le_mul_of_nonneg_left hQn (abs_nonneg _)
  nlinarith [h1, h2]

end PosSemidef

end Matrix
