/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# Linear forms of independent standard Gaussian vectors

Let `x j`, `j ∈ κ`, be independent vectors of i.i.d. standard Gaussian coordinates indexed by `ν`.
The linear forms `a p ⬝ᵥ x (c p)` form a centred Gaussian process, and two of them are uncorrelated
when they read different vectors. When they read the same vector, the covariance is the dot product
of the coefficients. For the perceptron, the vectors are the patterns and the linear forms are the
fields `N^{-1/2} σ ⬝ᵥ x j` of the configurations.

## Main declarations

* `ProbabilityTheory.isGaussianProcess_dotProduct_pi_gaussianReal`: the linear forms of one vector
  are a Gaussian process.
* `ProbabilityTheory.isGaussianProcess_dotProduct_pi_pi`: the linear forms are a Gaussian process.
* `ProbabilityTheory.integral_dotProduct_pi_pi`: they are centred.
* `ProbabilityTheory.integral_dotProduct_mul_dotProduct_pi_pi`: their covariance is
  `if i = j then a ⬝ᵥ b else 0`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- The law of independent vectors `x j`, `j ∈ κ`, of i.i.d. standard Gaussian coordinates. -/
local notation "gaussianVectors" => Measure.pi fun _ : κ => Measure.pi fun _ : ν => gaussianReal 0 1

/-- **Linear forms of one standard Gaussian vector form a Gaussian process.** -/
theorem isGaussianProcess_dotProduct_pi_gaussianReal {P : Type*} (a : P → ν → ℝ) :
    IsGaussianProcess (fun p (x : ν → ℝ) => a p ⬝ᵥ x)
      (Measure.pi fun _ : ν => gaussianReal 0 1) := by
  simpa only [Measure.infinitePi_eq_pi, dotProduct, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    using (isGaussianProcess_pi_gaussianReal (α := ν)).sum_clm_comp
      (fun p k => ContinuousLinearMap.lsmul ℝ ℝ (a p k)) (fun _ k => k)

/-- **Linear forms of independent standard Gaussian vectors form a Gaussian process.** -/
theorem isGaussianProcess_dotProduct_pi_pi {P : Type*} (a : P → ν → ℝ) (c : P → κ) :
    IsGaussianProcess (fun p (x : κ → ν → ℝ) => a p ⬝ᵥ x (c p)) gaussianVectors := by
  have hX : IsGaussianProcess (fun (j : κ) (x : κ → ν → ℝ) => x j) gaussianVectors := by
    refine iIndepFun.isGaussianProcess_of_hasGaussianLaw
      (fun j => ⟨(measurable_pi_apply j).aemeasurable, ?_⟩) (iIndepFun_pi fun _ => aemeasurable_id)
    rw [(measurePreserving_eval (fun _ : κ => Measure.pi fun _ : ν => gaussianReal 0 1)
      j).map_eq]
    infer_instance
  convert hX.sum_clm_comp (fun p k => a p k • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ν => ℝ) k) (fun p _ => c p) using 1
  ext p x
  simp [dotProduct]

/-- **Linear forms of independent standard Gaussian vectors are centred.** -/
theorem integral_dotProduct_pi_pi (a : ν → ℝ) (j : κ) :
    ∫ x, a ⬝ᵥ x j ∂gaussianVectors = 0 := by
  rw [integral_comp_eval (X := fun _ : κ => ν → ℝ) (μ := fun _ => _) (f := fun v => a ⬝ᵥ v)
    (by fun_prop)]
  exact integral_dotProduct_pi_gaussianReal _

/-- **The covariance of linear forms of independent standard Gaussian vectors**: forms of distinct
vectors are uncorrelated, and forms of the same vector have the dot product of the coefficients as
covariance. -/
theorem integral_dotProduct_mul_dotProduct_pi_pi [DecidableEq κ] (a b : ν → ℝ) (i j : κ) :
    ∫ x, (a ⬝ᵥ x i) * (b ⬝ᵥ x j) ∂gaussianVectors = if i = j then a ⬝ᵥ b else 0 := by
  have h := integral_sum_comp_mul_sum_comp_of_iIndepFun (I := Unit) (J := Unit)
    (iIndepFun_pi (μ := fun _ : κ => Measure.pi fun _ : ν => gaussianReal 0 1)
      (X := fun _ => id) fun _ => aemeasurable_id)
    (τ := fun _ => Measure.pi fun _ : ν => gaussianReal 0 1)
    (fun k => ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩)
    (fun _ => i) (fun _ => j) (f := fun _ v => a ⬝ᵥ v) (g := fun _ v => b ⬝ᵥ v)
    (fun _ => memLp_dotProduct_pi_gaussianReal _) (fun _ => memLp_dotProduct_pi_gaussianReal _)
    fun _ => integral_dotProduct_pi_gaussianReal _
  simp only [Finset.univ_unique, Finset.sum_singleton, id] at h
  rw [h]
  split_ifs
  · exact integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _
  · rfl

end ProbabilityTheory
