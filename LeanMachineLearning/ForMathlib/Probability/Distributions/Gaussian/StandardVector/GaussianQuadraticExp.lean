/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GaussianIntegralPosDef
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Exponential moments of quadratic forms in independent standard Gaussians

* `integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_pi_gaussianReal`:
  `E exp (-½ gᵀ B g + bᵀ g) = det (1 + B)^(-1/2) exp (½ bᵀ (1 + B)⁻¹ b)` for `g` standard
  Gaussian and `1 + B` positive definite.
* `integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_multivariateGaussian`: the same for a
  centred Gaussian vector of covariance `S`: the determinant is `det (1 + S B)`.
* `integral_exp_neg_half_sum_sq_pi_gaussianReal`: for an `M × N` matrix `X` of independent
  standard Gaussians and a deterministic `M × K` matrix `V`,
  `E exp (-½ ‖Vᵀ X‖²) = det (1 + Vᵀ V)^(-N/2)`: the Laplace transform of the Wishart matrix
  `X Xᵀ`. With `V = N^(-1/2) (x¹, …, x^K)` this is the exact disorder average of the replica
  method for sample covariance matrices (Krzakala–Zdeborová, Exercise 3.1).
-/

@[expose] public section

open MeasureTheory Matrix
open TauCeti.Probability (measurePreserving_ofLp_stdGaussian)
open scoped Real MatrixOrder

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`E exp (-½ gᵀ B g + bᵀ g) = det (1 + B)^(-1/2) exp (½ bᵀ (1 + B)⁻¹ b)`** for a standard
Gaussian vector `g` and `1 + B` positive definite. -/
theorem integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_pi_gaussianReal
    {B : Matrix ι ι ℝ} (hB : (1 + B).PosDef) (b : ι → ℝ) :
    ∫ g : ι → ℝ, Real.exp (-(1 / 2 * (g ⬝ᵥ B *ᵥ g)) + b ⬝ᵥ g)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      (√(1 + B).det)⁻¹ * Real.exp (1 / 2 * (b ⬝ᵥ (1 + B)⁻¹ *ᵥ b)) := by
  have hm : Measurable fun g : ι → ℝ => Real.exp (-(1 / 2 * (g ⬝ᵥ B *ᵥ g)) + b ⬝ᵥ g) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hc : ∀ x : EuclideanSpace ℝ ι,
      (2 * π) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) =
        (√(2 * π) ^ Fintype.card ι)⁻¹ := fun _ => by
    rw [finrank_euclideanSpace, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  have hdens : ∀ x : EuclideanSpace ℝ ι,
      (ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / 2))).toReal •
        Real.exp (-(1 / 2 * (x.ofLp ⬝ᵥ B *ᵥ x.ofLp)) + b ⬝ᵥ x.ofLp) =
      Real.exp (-(1 / 2 * (x.ofLp ⬝ᵥ (1 + B) *ᵥ x.ofLp)) + b ⬝ᵥ x.ofLp) /
        √(2 * π) ^ Fintype.card ι := fun x => by
    have hsq : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), hc x, hsq, add_mulVec, one_mulVec,
      dotProduct_add, mul_assoc, ← Real.exp_add, inv_mul_eq_div]
    congr 2
    ring
  have h2π : √((2 * π) ^ Fintype.card ι) = √(2 * π) ^ Fintype.card ι := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [← measurePreserving_ofLp_stdGaussian.map_eq,
    integral_map (by fun_prop) hm.aestronglyMeasurable,
    TauCeti.Probability.stdGaussian_eq_withDensity_norm,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [hdens]
  rw [integral_div, integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_of_posDef _ hB b,
    Real.sqrt_div (by positivity), h2π]
  have h0 : √(2 * π) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp

/-- **Exponential moments of a quadratic form in a Gaussian vector** of covariance `S`:
`E exp (-½ xᵀ B x + bᵀ x) = det (1 + S B)^(-1/2) exp (½ bᵀ (1 + S B)⁻¹ S b)`. -/
theorem integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_multivariateGaussian
    {S B : Matrix ι ι ℝ} (hS : S.PosSemidef) (hB : B.PosSemidef) (b : ι → ℝ) :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 * (x ⬝ᵥ B *ᵥ x)) + b ⬝ᵥ x)
        ∂(multivariateGaussian 0 S) =
      (√(1 + S * B).det)⁻¹ * Real.exp (1 / 2 * (b ⬝ᵥ ((1 + S * B)⁻¹ * S) *ᵥ b)) := by
  set Q : Matrix ι ι ℝ := CFC.sqrt S with hQ
  have hQQ : Q * Q = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hQH : Qᴴ = Q := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hQT : Qᵀ = Q := by rwa [conjTranspose_eq_transpose_of_trivial] at hQH
  have hM : (1 + Q * B * Q).PosDef := by
    have h := hB.conjTranspose_mul_mul_same Q
    rw [hQH] at h
    exact PosDef.one.add_posSemidef h
  have hdet : (1 + Q * B * Q).det = (1 + S * B).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, hQQ, det_one_add_mul_comm]
  have hinv : (1 + S * B)⁻¹ * S = Q * (1 + Q * B * Q)⁻¹ * Q := by
    have hMu : IsUnit (1 + Q * B * Q).det := hM.det_pos.ne'.isUnit
    have hNu : IsUnit (1 + S * B).det := hdet ▸ hMu
    have hcomm : (1 + S * B) * Q = Q * (1 + Q * B * Q) := by
      simp only [← hQQ, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    have h : (1 + S * B)⁻¹ * Q = Q * (1 + Q * B * Q)⁻¹ := by
      have h' := congrArg (fun X => (1 + S * B)⁻¹ * X * (1 + Q * B * Q)⁻¹) hcomm
      simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hNu, Matrix.one_mul] at h'
      rwa [Matrix.mul_assoc _ (1 + Q * B * Q), mul_nonsing_inv _ hMu, Matrix.mul_one,
        eq_comm] at h'
    rw [← h, Matrix.mul_assoc, hQQ]
  have hquad : ∀ g : ι → ℝ, -(1 / 2 * (Q *ᵥ g ⬝ᵥ B *ᵥ (Q *ᵥ g))) + b ⬝ᵥ Q *ᵥ g =
      -(1 / 2 * (g ⬝ᵥ (Q * B * Q) *ᵥ g)) + Q *ᵥ b ⬝ᵥ g := fun g => by
    have h : ∀ v : ι → ℝ, Q *ᵥ g ⬝ᵥ v = g ⬝ᵥ Q *ᵥ v := fun v => by
      rw [dotProduct_mulVec g, ← mulVec_transpose, hQT]
    rw [h, mulVec_mulVec, mulVec_mulVec, dotProduct_mulVec b, ← mulVec_transpose, hQT]
  have hm : Measurable fun x : EuclideanSpace ℝ ι =>
      Real.exp (-(1 / 2 * (x ⬝ᵥ B *ᵥ x)) + b ⬝ᵥ x) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hm' : Measurable fun g : ι → ℝ =>
      Real.exp (-(1 / 2 * (g ⬝ᵥ (Q * B * Q) *ᵥ g)) + Q *ᵥ b ⬝ᵥ g) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hb : b ⬝ᵥ ((1 + S * B)⁻¹ * S) *ᵥ b = Q *ᵥ b ⬝ᵥ (1 + Q * B * Q)⁻¹ *ᵥ (Q *ᵥ b) := by
    rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec b, ← mulVec_transpose, hQT]
  rw [multivariateGaussian, integral_map (by fun_prop) hm.aestronglyMeasurable, hb, ← hdet]
  rw [← integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_pi_gaussianReal hM,
    ← measurePreserving_ofLp_stdGaussian.map_eq,
    integral_map (by fun_prop) hm'.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [zero_add, ofLp_toEuclideanCLM, ← hQ, hquad]

/-- **The Laplace transform of a Wishart matrix**: for independent standard Gaussians `X (i, j)`
and a deterministic matrix `V`, `E exp (-½ ∑_{k, j} (∑_i V i k * X (i, j))²)` is
`det (1 + Vᵀ V)^(-N/2)`, `N` the number of columns. -/
theorem integral_exp_neg_half_sum_sq_pi_gaussianReal {m n κ : Type*} [Fintype m]
    [Fintype n] [Fintype κ] [DecidableEq κ] (V : Matrix m κ ℝ) :
    ∫ X : m × n → ℝ, Real.exp (-(1 / 2 * ∑ k, ∑ j, (∑ i, V i k * X (i, j)) ^ 2))
        ∂(Measure.pi fun _ : m × n => gaussianReal 0 1) =
      (√(1 + Vᵀ * V).det)⁻¹ ^ Fintype.card n := by
  classical
  set F : (m → ℝ) → ℝ := fun g => Real.exp (-(1 / 2 * (g ⬝ᵥ (V * Vᵀ) *ᵥ g))) with hF
  have hquad : ∀ g : m → ℝ, g ⬝ᵥ (V * Vᵀ) *ᵥ g = ∑ k, (∑ i, V i k * g i) ^ 2 := fun g => by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec, transpose_apply, sq]
  have hFX : ∀ X : m × n → ℝ,
      Real.exp (-(1 / 2 * ∑ k, ∑ j, (∑ i, V i k * X (i, j)) ^ 2)) = ∏ j, F fun i => X (i, j) := by
    intro X
    simp only [hF, hquad, ← Real.exp_sum]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm]
  -- the columns are independent standard Gaussian vectors
  have h1 := measurePreserving_curry_symm (ι := n) (κ := m) (X := ℝ)
    fun _ _ => gaussianReal 0 1
  have h2 := measurePreserving_piCongrLeft (fun _ : m × n => gaussianReal 0 1)
    (Equiv.prodComm n m)
  have h := h2.comp h1
  have hcol : ∀ (W : n → m → ℝ) (i : m) (j : n),
      (MeasurableEquiv.piCongrLeft (fun _ : m × n => ℝ) (Equiv.prodComm n m))
        ((MeasurableEquiv.curry n m ℝ).symm W) (i, j) = W j i := fun W i j => by
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : m × n => ℝ) (Equiv.prodComm n m)
      ((MeasurableEquiv.curry n m ℝ).symm W) (j, i)
  simp only [hFX]
  rw [← h.integral_comp ((MeasurableEquiv.piCongrLeft (fun _ : m × n => ℝ)
    (Equiv.prodComm n m)).measurableEmbedding.comp
      (MeasurableEquiv.curry n m ℝ).symm.measurableEmbedding)]
  simp only [Function.comp_apply, hcol]
  have hpd : (1 + V * Vᵀ).PosDef := by
    have h := posSemidef_self_mul_conjTranspose V
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact PosDef.one.add_posSemidef h
  have h1F : ∫ g, F g ∂(Measure.pi fun _ : m => gaussianReal 0 1) = (√(1 + V * Vᵀ).det)⁻¹ := by
    simpa [hF] using
      integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_pi_gaussianReal hpd 0
  rw [integral_fintype_prod_eq_pow (ι := n) F, h1F, det_one_add_mul_comm]

end ProbabilityTheory
