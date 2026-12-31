/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.ReLU.ArcCosine
import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import LeanMachineLearning.Optimization.NTK.ReLU.ChoSaul

/-!
# The ReLU NTK in closed form

For unit vectors `x, x'` the limiting NTK of the ReLU network is
`k(x, x') = xᵀx' · (π − arccos(xᵀx')) / (2π)` (Proposition 4.2 of Telgarsky 2021).

The Gaussian input is reduced to two dimensions through the pushforward of the standard Gaussian
on `ℝᵈ` along the linear map `w ↦ (xᵀw, x'ᵀw)`, which is a centred Gaussian whose covariance is the
Gram matrix of the two rows (`ProbabilityTheory.map_mulVec_multivariateGaussian`).
The two-dimensional orthant computation is
`expected_reluIndicator_mul_reluIndicator_eq_halfspace_sector`.
-/
@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Matrix

namespace NTK

open NeuralNetwork (relu threshold)

variable {d : ℕ}

/-- The dot product of two unit vectors lies in `[-1, 1]` (Cauchy–Schwarz). -/
lemma dotProduct_mem_Icc_of_unit {x x' : Fin d → ℝ} (hx : x ⬝ᵥ x = 1) (hx' : x' ⬝ᵥ x' = 1) :
    x ⬝ᵥ x' ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_dotProduct_le_of_self_le x x' hx.le hx'.le)

/--
**Orthant probability for two half-spaces.** For unit vectors `x, x'`, the standard Gaussian gives
the intersection of the half-spaces `{w | wᵀx ≥ 0}` and `{w | wᵀx' ≥ 0}` the mass
`(π − arccos(xᵀx')) / (2π)`.

The pair `(wᵀx, wᵀx')` is a centred Gaussian with covariance `!![1, ρ; ρ, 1]`, `ρ = xᵀx'`
(`ProbabilityTheory.map_mulVec_multivariateGaussian`); the two-dimensional computation is
`expected_reluIndicator_mul_reluIndicator_eq_halfspace_sector`. See Section 4.3 (Proposition 4.2)
of Telgarsky's Deep Learning Theory lecture notes or Cho & Saul (2009), "Kernel Methods for Deep
Learning".
-/
lemma prob_halfspace_intersect
    (x x' : Fin d → ℝ)
    (hx : x ⬝ᵥ x = 1)
    (hx' : x' ⬝ᵥ x' = 1) :
    ∫ w : Fin d → ℝ, threshold (w ⬝ᵥ x) * threshold (w ⬝ᵥ x') ∂(Measure.pi fun _ : Fin d =>
        gaussianReal 0 1) =
      (Real.pi - Real.arccos (x ⬝ᵥ x')) / (2 * Real.pi) := by
  have hρ := dotProduct_mem_Icc_of_unit hx hx'
  let A : Matrix (Fin 2) (Fin d) ℝ := Matrix.of ![x, x']
  have hAA : A * Aᵀ = !![1, x ⬝ᵥ x'; x ⬝ᵥ x', 1] := by
    have hxx : ∑ k, x k * x k = 1 := hx
    have hxx' : ∑ k, x' k * x' k = 1 := hx'
    have hcomm : ∑ k, x' k * x k = x ⬝ᵥ x' := by rw [dotProduct_comm]; rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, hxx, hxx', hcomm, dotProduct]
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (matrixCLM A) =
      multivariateGaussian 0 !![1, x ⬝ᵥ x'; x ⬝ᵥ x', 1] := by
    rw [← multivariateGaussian_zero_one, ← hAA, funext (matrixCLM_apply A)]
    simpa using map_mulVec_multivariateGaussian 0 1 Matrix.PosSemidef.one A
  rw [integral_gaussianRowMeasure_eq_integral_stdGaussian
    (f := fun w => threshold (w ⬝ᵥ x) * threshold (w ⬝ᵥ x'))]
  have hint : ∫ y : EuclideanSpace ℝ (Fin d),
        threshold (y.ofLp ⬝ᵥ x) * threshold (y.ofLp ⬝ᵥ x')
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z : EuclideanSpace ℝ (Fin 2), threshold (z.ofLp 0) * threshold (z.ofLp 1)
        ∂(multivariateGaussian 0 !![1, x ⬝ᵥ x'; x ⬝ᵥ x', 1]) := by
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2) => threshold (z.ofLp 0) * threshold (z.ofLp 1))
        (Measure.map (matrixCLM A) (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
      (((NeuralNetwork.measurable_threshold.comp (EuclideanSpace.proj (0 : Fin 2)).measurable).mul
        (NeuralNetwork.measurable_threshold.comp (EuclideanSpace.proj (1 : Fin 2)).measurable)
        ).stronglyMeasurable).aestronglyMeasurable
    rw [← hmap, integral_map (matrixCLM A).continuous.measurable.aemeasurable hmeas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [matrixCLM_apply, A, dotProduct_comm y.ofLp]
  rw [hint]
  exact expected_reluIndicator_mul_reluIndicator_eq_halfspace_sector (x ⬝ᵥ x') hρ

/-- **Proposition 4.2** (ReLU NTK closed form, Telgarsky 2021).
For `σ' = 1[· ≥ 0]` (the ReLU derivative) and `x, x' ∈ ℝᵈ` with
`x ⬝ᵥ x = x' ⬝ᵥ x' = 1`:
  `k(x, x') = (xᵀx') · (π − arccos(xᵀx')) / (2π)`.

**Proof sketch:**
- By rotational invariance of `𝒩(0, Iᵈ)`, we may project `w` onto `span(x, x')`.
- In the 2D plane, `w` is effectively uniform on the unit circle.
- The event `{wᵀx ≥ 0} ∩ {wᵀx' ≥ 0}` is a sector of angle `π − θ` where `θ = arccos(xᵀx')`.
- The probability of this sector is `(π − θ)/(2π)`.
- Multiplying by `xᵀx'` gives the result. -/
theorem reluNTK_closedForm
    (x x' : Fin d → ℝ)
    (hx : x ⬝ᵥ x = 1)
    (hx' : x' ⬝ᵥ x' = 1) :
    shallowLimitingNTK threshold x x' =
      (x ⬝ᵥ x') * (Real.pi - Real.arccos (x ⬝ᵥ x')) / (2 * Real.pi) := by
  simp only [shallowLimitingNTK_def]
  rw [prob_halfspace_intersect x x' hx hx']
  ring

/-- The ReLU NTK is nonneg when `xᵀx' ≥ 0`. -/
lemma reluNTK_nonneg_of_nonneg_inner
    (x x' : Fin d → ℝ)
    (hx : x ⬝ᵥ x = 1) (hx' : x' ⬝ᵥ x' = 1)
    (hinn : 0 ≤ x ⬝ᵥ x') :
    0 ≤ shallowLimitingNTK threshold x x' := by
  rw [reluNTK_closedForm x x' hx hx']
  apply div_nonneg
  · apply mul_nonneg hinn
    linarith [Real.arccos_le_pi (x ⬝ᵥ x'), Real.pi_pos]
  · linarith [Real.pi_pos]

/-- The ReLU NTK at equal inputs normalized by the local inner product. -/
lemma reluNTK_self
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x = 1) :
    shallowLimitingNTK threshold x x = 1 / 2 := by
  rw [reluNTK_closedForm x x hx hx]
  rw [hx]
  simp [Real.arccos_one]
  ring_nf
  simp [Real.pi_pos.ne']

end NTK

end
