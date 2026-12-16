/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GaussianIntegralPosDef
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.StdGaussianRadial
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Exponential moments of quadratic forms in independent standard Gaussians

* `integral_exp_neg_half_dotProduct_mulVec_pi_gaussianReal`:
  `E exp (-½ gᵀ B g) = det (1 + B)^(-1/2)` for `g` standard Gaussian and `B` positive
  semidefinite.
* `integral_exp_neg_half_sum_sq_pi_gaussianReal`: for an `M × N` matrix `X` of independent
  standard Gaussians and a deterministic `M × K` matrix `V`,
  `E exp (-½ ‖Vᵀ X‖²) = det (1 + Vᵀ V)^(-N/2)`: the Laplace transform of the Wishart matrix
  `X Xᵀ`. With `V = N^(-1/2) (x¹, …, x^K)` this is the exact disorder average of the replica
  method for sample covariance matrices (Krzakala–Zdeborová, Exercise 3.1).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Real

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`E exp (-½ gᵀ B g) = det (1 + B)^(-1/2)`** for a standard Gaussian vector `g` and a
positive semidefinite `B`. -/
theorem integral_exp_neg_half_dotProduct_mulVec_pi_gaussianReal {B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) :
    ∫ g : ι → ℝ, Real.exp (-(1 / 2 * (g ⬝ᵥ B *ᵥ g)))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = (√(1 + B).det)⁻¹ := by
  have hm : Measurable fun g : ι → ℝ => Real.exp (-(1 / 2 * (g ⬝ᵥ B *ᵥ g))) := by
    simp only [dotProduct, mulVec]
    fun_prop
  rw [pi_gaussianReal_eq_map_stdGaussian, integral_map (by fun_prop) hm.aestronglyMeasurable,
    stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_exp_neg_half_dotProduct_mulVec_div_sqrt_two_pi_pow (1 + B)
      (PosDef.one.add_posSemidef hB)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hsq : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hc : (2 * π) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) =
      (√(2 * π) ^ Fintype.card ι)⁻¹ := by
    rw [finrank_euclideanSpace, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), hc, hsq, add_mulVec, one_mulVec, dotProduct_add,
    mul_assoc, ← Real.exp_add, inv_mul_eq_div]
  congr 2
  ring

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
  have hpsd : (V * Vᵀ).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose V
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  rw [integral_fintype_prod_eq_pow (ι := n) F, hF,
    integral_exp_neg_half_dotProduct_mulVec_pi_gaussianReal hpsd, det_one_add_mul_comm]

end ProbabilityTheory
