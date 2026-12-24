/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial

/-!
# Matrix images of a vector of independent standard Gaussians
-/

public section

open MeasureTheory Matrix

namespace ProbabilityTheory

/-- **Row-orthonormal maps preserve the product Gaussian.** If `A Aᵀ = 1`, then `A x` is a
standard Gaussian vector for `x` with i.i.d. standard normal coordinates. -/
theorem map_pi_gaussianReal_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (hA : A * Aᵀ = 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => A *ᵥ x) =
      Measure.pi fun _ : κ => gaussianReal 0 1 := by
  classical
  have h := map_mulVec_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1
    Matrix.PosSemidef.one A
  rw [multivariateGaussian_zero_one] at h
  have hm : (fun x : EuclideanSpace ℝ ι => A *ᵥ x.ofLp) =
      (fun y : EuclideanSpace ℝ κ => y.ofLp) ∘ (fun x : EuclideanSpace ℝ ι =>
        (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ κ)) := rfl
  rw [pi_gaussianReal_eq_map_stdGaussian (κ := ι), pi_gaussianReal_eq_map_stdGaussian (κ := κ),
    Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map (fun x : EuclideanSpace ℝ ι => A *ᵥ x.ofLp) _ = _
  rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), h]
  simp [hA, multivariateGaussian_zero_one]

end ProbabilityTheory
