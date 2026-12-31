/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The Gaussian integral with a positive-definite precision matrix

Footnote 2 of Krzakala--Zdeborová, Section 3.2.1, which "is used in 90% of replica computations":
for a real symmetric positive-definite matrix `A`,
`∫ exp (-½ zᵀ A z) dz = √((2π)^n / det A)` over `EuclideanSpace ℝ ι`.

The proof substitutes `z ↦ √A z` (Jacobian `det √A = √(det A)`), reducing the integral to the
isotropic Gaussian computed by `GaussianFourier`.

* `integral_exp_neg_half_dotProduct_mulVec_of_posDef`: the formula.
* `integrable_exp_neg_half_dotProduct_mulVec_of_posDef`: the integrand is integrable.
* `integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_of_posDef`: the same with a linear term
  `bᵀ z`, which multiplies the value by `exp (½ bᵀ A⁻¹ b)`.
* `integral_comp_toEuclideanCLM`: a matrix substitution rescales by the inverse absolute
  determinant; `map_toEuclideanCLM_volume` is the corresponding statement for the measure.
* `half_dotProduct_mulVec_eq_half_normSq`: `½ zᵀ A z = ½ ‖√A z‖²` for `A` positive semidefinite.
* `normSq_toEuclideanCLM`, `normSq_sqrt_inv`, `det_sqrt_sq`,
  `sqrt_two_pi_pow_div_det_eq`: the supporting
  identities for `√A` and the normalizing constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators MatrixOrder RealInnerProductSpace

-- The Lebesgue measure on `EuclideanSpace ℝ ι` is the transport of the product measure on
-- `ι → ℝ` along the canonical equivalence; an invertible matrix therefore rescales it by the
-- absolute determinant, exactly as on `ℝⁿ`.
theorem map_toEuclideanCLM_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    Measure.map (fun x : EuclideanSpace ℝ ι => toEuclideanCLM (𝕜 := ℝ) M x) volume =
      ENNReal.ofReal (|(M.det)⁻¹|) • volume := by
  have hvol_pi : Measure.map (fun x : ι → ℝ => WithLp.toLp 2 x) (volume : Measure (ι → ℝ)) =
      (volume : Measure (EuclideanSpace ℝ ι)) :=
    (PiLp.volume_preserving_toLp ι).map_eq
  symm
  calc
    ENNReal.ofReal (|(M.det)⁻¹|) • (volume : Measure (EuclideanSpace ℝ ι))
        = ENNReal.ofReal (|(M.det)⁻¹|) •
            Measure.map (fun x : ι → ℝ => WithLp.toLp 2 x) (volume : Measure (ι → ℝ)) := by
            rw [← hvol_pi]
    _ = Measure.map (fun x : ι → ℝ => WithLp.toLp 2 x)
          (ENNReal.ofReal (|(M.det)⁻¹|) • (volume : Measure (ι → ℝ))) := by
            rw [Measure.map_smul _ (PiLp.volume_preserving_toLp ι).measurable.aemeasurable]
    _ = Measure.map (fun x : ι → ℝ => WithLp.toLp 2 x)
          (Measure.map M.mulVecLin (volume : Measure (ι → ℝ))) := by
            rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM]
    _ = Measure.map (fun x : ι → ℝ => WithLp.toLp 2 (M.mulVecLin x))
          (volume : Measure (ι → ℝ)) := by
            rw [Measure.map_map (PiLp.volume_preserving_toLp ι).measurable
              (LinearMap.continuous_on_pi M.mulVecLin).measurable]
            rfl
    _ = Measure.map (fun x : EuclideanSpace ℝ ι => toEuclideanCLM (𝕜 := ℝ) M x)
          (Measure.map (fun y : ι → ℝ => WithLp.toLp 2 y) (volume : Measure (ι → ℝ))) := by
          simpa [Function.comp_def, toEuclideanCLM_toLp, Matrix.mulVecLin_apply] using
            (Measure.map_map (toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable
              (PiLp.volume_preserving_toLp ι).measurable).symm
    _ = Measure.map (fun x : EuclideanSpace ℝ ι => toEuclideanCLM (𝕜 := ℝ) M x) volume := by
            rw [← hvol_pi]

-- Integral form of the change of variables: substituting `y ↦ toEuclideanCLM M y` rescales by
-- the inverse absolute determinant.
theorem integral_comp_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ ι → G) (hf : Continuous f) :
    (∫ y : EuclideanSpace ℝ ι, f (toEuclideanCLM (𝕜 := ℝ) M y) ∂volume) =
      (|(M.det)⁻¹| : ℝ) • ∫ z : EuclideanSpace ℝ ι, f z ∂volume := by
  calc
    (∫ y : EuclideanSpace ℝ ι, f (toEuclideanCLM (𝕜 := ℝ) M y) ∂volume)
        = ∫ z : EuclideanSpace ℝ ι, f z
            ∂Measure.map (fun y : EuclideanSpace ℝ ι => toEuclideanCLM (𝕜 := ℝ) M y) volume :=
          (MeasureTheory.integral_map
            (toEuclideanCLM (𝕜 := ℝ) M).continuous.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ z : EuclideanSpace ℝ ι, f z
          ∂(ENNReal.ofReal (|(M.det)⁻¹|) • volume) := by
          rw [map_toEuclideanCLM_volume M hM]
    _ = (ENNReal.ofReal (|(M.det)⁻¹|)).toReal • ∫ z : EuclideanSpace ℝ ι, f z ∂volume := by
          rw [MeasureTheory.integral_smul_measure]
    _ = (|(M.det)⁻¹| : ℝ) • ∫ z : EuclideanSpace ℝ ι, f z ∂volume := by
          simp

-- The quadratic form of a positive-semidefinite matrix is the squared norm of its square root:
-- `(1/2) z ⬝ᵥ A z = (1/2) * ‖sqrt A · z‖²`.
theorem half_dotProduct_mulVec_eq_half_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (z : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z) =
      (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z‖ ^ 2 := by
  have hL : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)) :=
    (CFC.sqrt_nonneg A).isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℝ))
  have hadj :
      inner ℝ z (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)
        (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z)) =
        inner ℝ (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z)
          (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rw [hL.adjoint_eq]
  calc
    (1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z) = (1 / 2 : ℝ) * inner ℝ z (toEuclideanCLM (𝕜 := ℝ) A z) := by
      congr 1
      rw [inner_toEuclideanCLM]
    _ = (1 / 2 : ℝ) * inner ℝ (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z)
          (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z) := by
      congr 1
      calc
        inner ℝ z (toEuclideanCLM (𝕜 := ℝ) A z)
            = inner ℝ z (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A * CFC.sqrt A) z) := by
              rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
        _ = inner ℝ z (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)
              (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z)) := by
              rw [map_mul]
              simp [ContinuousLinearMap.mul_def]
        _ = inner ℝ (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z)
              (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z) := hadj
    _ = (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z‖ ^ 2 := by
      congr 1
      rw [real_inner_self_eq_norm_sq]

-- For a self-adjoint matrix `S`, the squared Euclidean norm of `S · t` is the quadratic form
-- `t ⬝ᵥ (S * S) *ᵥ t`.
theorem normSq_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) S))
    (t : EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) S t‖ ^ 2 = t ⬝ᵥ (S * S) *ᵥ t := by
  calc
    ‖toEuclideanCLM (𝕜 := ℝ) S t‖ ^ 2
        = inner ℝ (toEuclideanCLM (𝕜 := ℝ) S t) (toEuclideanCLM (𝕜 := ℝ) S t) := by
          rw [← real_inner_self_eq_norm_sq]
    _ = inner ℝ t (toEuclideanCLM (𝕜 := ℝ) S (toEuclideanCLM (𝕜 := ℝ) S t)) := by
          rw [← ContinuousLinearMap.adjoint_inner_right]
          rw [hS.adjoint_eq]
    _ = inner ℝ t (toEuclideanCLM (𝕜 := ℝ) (S * S) t) := by
          rw [map_mul]
          simp [ContinuousLinearMap.mul_def]
    _ = t ⬝ᵥ (S * S) *ᵥ t := by
          rw [inner_toEuclideanCLM]

-- The squared norm of the inverse square root applied to `t` is the covariance quadratic form
-- `t ⬝ᵥ A⁻¹ *ᵥ t`: `(sqrt A)⁻¹` is the (nonnegative) inverse square root, so its square is `A⁻¹`.
theorem normSq_sqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (t : EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt A)⁻¹) t‖ ^ 2 = t ⬝ᵥ (A⁻¹) *ᵥ t := by
  have hT_nonneg : 0 ≤ (CFC.sqrt A)⁻¹ := by
    simpa using (Matrix.PosSemidef.inv (CFC.sqrt_nonneg A)).nonneg
  have hT_selfadj : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt A)⁻¹)) :=
    hT_nonneg.isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℝ))
  calc
    ‖toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt A)⁻¹) t‖ ^ 2
        = t ⬝ᵥ (((CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹) *ᵥ t := by
          exact normSq_toEuclideanCLM ((CFC.sqrt A)⁻¹) hT_selfadj t
    _ = t ⬝ᵥ ((CFC.sqrt A * CFC.sqrt A)⁻¹) *ᵥ t := by
          congr 1
          rw [Matrix.mul_inv_rev]
    _ = t ⬝ᵥ (A⁻¹) *ᵥ t := by
          rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

/-- Squaring the determinant of the positive square root recovers the determinant. -/
theorem det_sqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ((CFC.sqrt A).det) ^ 2 = A.det := by
  calc
    ((CFC.sqrt A).det) ^ 2 = (CFC.sqrt A * CFC.sqrt A).det := by
      rw [Matrix.det_mul]
      ring
    _ = A.det := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

/-- The normalization constant of the Gaussian integral of a positive definite matrix `A`:
`√((2π)ⁿ / det A) = |(det √A)⁻¹| (π / (1/2))^(n/2)`. -/
theorem sqrt_two_pi_pow_div_det_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) =
      (|(CFC.sqrt A).det⁻¹| : ℝ) * (Real.pi / (1 / 2 : ℝ)) ^ (Fintype.card ι / 2 : ℝ) := by
  have hL_sq := det_sqrt_sq A hA
  have hA_det_pos : 0 < A.det := hA.det_pos
  have hL_abs : |(CFC.sqrt A).det| = Real.sqrt (A.det) := by
    rw [← hL_sq, Real.sqrt_sq_eq_abs]
  have hsq : Real.sqrt ((2 * Real.pi) ^ Fintype.card ι) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (2 * Real.pi))]
    congr 1
    ring
  calc
    Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det)
        = Real.sqrt ((A.det)⁻¹ * (2 * Real.pi) ^ Fintype.card ι) := by
          congr 1
          field_simp [ne_of_gt hA_det_pos]
    _ = (|(CFC.sqrt A).det⁻¹| : ℝ) * Real.sqrt ((2 * Real.pi) ^ Fintype.card ι) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ (A.det)⁻¹), Real.sqrt_inv, ← hL_abs, ← abs_inv]
    _ = (|(CFC.sqrt A).det⁻¹| : ℝ) * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) := by
          rw [hsq]
    _ = (|(CFC.sqrt A).det⁻¹| : ℝ) * (Real.pi / (1 / 2 : ℝ)) ^ (Fintype.card ι / 2 : ℝ) := by
          rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring_nf]

-- The full finite-dimensional Gaussian integral with a positive-definite precision matrix:
-- `∫ exp (-(1/2) z ⬝ᵥ A z) dz = sqrt ((2π)^n / det A)`.  The proof substitutes
-- `z ↦ sqrt A · z` (a linear change of variables with Jacobian `det (sqrt A) = sqrt (det A)`),
-- reducing the integral to the isotropic Gaussian computed by `GaussianFourier`.
theorem integral_exp_neg_half_dotProduct_mulVec_of_posDef {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    (∫ z : EuclideanSpace ℝ ι, Real.exp (-((1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z))) ∂volume) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) := by
  have hL_sq := det_sqrt_sq A hA
  have hL_det_ne : (CFC.sqrt A).det ≠ 0 := by
    intro hzero
    have : ((CFC.sqrt A).det) ^ 2 = 0 := by rw [hzero, zero_pow two_ne_zero]
    rw [hL_sq] at this
    exact (ne_of_gt hA.det_pos) this
  have hiso : (∫ y : EuclideanSpace ℝ ι, Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2)) ∂volume) =
      (Real.pi / (1 / 2 : ℝ)) ^ (Fintype.card ι / 2 : ℝ) := by
    convert GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ ι)
      (b := 1 / 2) (by norm_num) using 1
    · ring_nf
    · simp
  calc
    (∫ z : EuclideanSpace ℝ ι, Real.exp (-((1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z))) ∂volume)
        = ∫ z : EuclideanSpace ℝ ι,
            Real.exp (-((1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z‖ ^ 2)) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [half_dotProduct_mulVec_eq_half_normSq A hA.posSemidef z]
    _ = (|(CFC.sqrt A).det⁻¹| : ℝ) •
          ∫ y : EuclideanSpace ℝ ι, Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2)) ∂volume := by
          rw [← integral_comp_toEuclideanCLM (CFC.sqrt A) hL_det_ne
            (fun y : EuclideanSpace ℝ ι => Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2))) (by fun_prop)]
    _ = (|(CFC.sqrt A).det⁻¹| : ℝ) * (Real.pi / (1 / 2 : ℝ)) ^ (Fintype.card ι / 2 : ℝ) := by
          rw [hiso]
          simp
    _ = Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) := (sqrt_two_pi_pow_div_det_eq A hA).symm

/-- The exponential of a negative definite quadratic form is integrable for the Lebesgue measure. -/
theorem integrable_exp_neg_half_dotProduct_mulVec_of_posDef {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    Integrable fun z : EuclideanSpace ℝ ι => Real.exp (-((1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z))) := by
  classical
  refine not_imp_comm.1 integral_undef ?_
  rw [integral_exp_neg_half_dotProduct_mulVec_of_posDef A hA]
  have := hA.det_pos
  positivity

/-- **The Gaussian integral with a linear term**:
`∫ exp (-½ zᵀ A z + bᵀ z) dz = √((2π)^n / det A) exp (½ bᵀ A⁻¹ b)`, by completing the square. -/
theorem integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_of_posDef {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosDef) (b : ι → ℝ) :
    ∫ z : EuclideanSpace ℝ ι, Real.exp (-((1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z)) + b ⬝ᵥ z) =
      √((2 * Real.pi) ^ Fintype.card ι / A.det) * Real.exp (1 / 2 * (b ⬝ᵥ A⁻¹ *ᵥ b)) := by
  set m : EuclideanSpace ℝ ι := WithLp.toLp 2 (A⁻¹ *ᵥ b) with hm
  have hAm : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
  have hsymm : ∀ v w : ι → ℝ, v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := fun v w => by
    have hT : Aᵀ = A := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hA.1
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  rw [← integral_add_right_eq_self _ m,
    ← integral_exp_neg_half_dotProduct_mulVec_of_posDef A hA, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← Real.exp_add, hm, WithLp.ofLp_add]
  congr 1
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_add,
    hsymm (A⁻¹ *ᵥ b) x.ofLp, hAm, dotProduct_comm x.ofLp b, dotProduct_comm (A⁻¹ *ᵥ b) b]
  ring

/-- The normalized form of the Gaussian integral (Krzakala--Zdeborová, Section 3.2.1, footnote 2):
`(det A)^{-1/2} = ∫ dz/(2π)^{n/2} exp(-½ zᵀ A z)`, which expresses `det(A - λ)^{-1/2}` as an
integral. -/
theorem integral_exp_neg_half_dotProduct_mulVec_div_sqrt_two_pi_pow {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∫ z : EuclideanSpace ℝ ι, Real.exp (-((1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z))) /
        √(2 * Real.pi) ^ Fintype.card ι = (√A.det)⁻¹ := by
  have hp : √(2 * Real.pi) ^ Fintype.card ι = √((2 * Real.pi) ^ Fintype.card ι) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [integral_div, integral_exp_neg_half_dotProduct_mulVec_of_posDef A hA, hp,
    ← Real.sqrt_div (by positivity [hA.det_pos])]
  rw [show (2 * Real.pi) ^ Fintype.card ι / A.det / (2 * Real.pi) ^ Fintype.card ι =
    (A.det)⁻¹ by field_simp [hA.det_pos.ne']]
  rw [Real.sqrt_inv]
