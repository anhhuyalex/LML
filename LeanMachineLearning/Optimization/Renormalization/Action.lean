/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GaussianIntegralPosDef
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MultivariateGaussianTilted

/-!
# The quadratic action

An action `S : Ω → ℝ` relative to a reference measure `μ` represents the exponential tilt
`μ.tilted (-S)`, with partition function `∫ x, exp (-S x) ∂μ`.  This file treats the quadratic
action `S z = zᵀ P z / 2` on a Euclidean space with Lebesgue measure as reference.  For a positive
definite covariance `K` and precision matrix `P = K⁻¹` its law is the centered Gaussian with
covariance `K`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace Renormalization

variable {ι : Type*} [Fintype ι]

/-- The quadratic action with precision matrix `P`. -/
def quadraticAction (P : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z (P *ᵥ z)

/-- The defining formula of `quadraticAction`, for rewriting. -/
theorem quadraticAction_def (P : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    quadraticAction P z =
      (1 / 2 : ℝ) * dotProduct z (P *ᵥ z) := rfl

/-- The quadratic action with a fixed precision matrix is continuous. -/
theorem continuous_quadraticAction (P : Matrix ι ι ℝ) : Continuous (quadraticAction P) := by
  simp only [funext (quadraticAction_def P)]
  fun_prop

/-- The exponential weight of a positive definite quadratic action is integrable for the Lebesgue
measure. -/
theorem integrable_exp_neg_quadraticAction_of_posDef (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    Integrable (fun z : EuclideanSpace ℝ ι => Real.exp (-(quadraticAction P z))) volume :=
  integrable_exp_neg_half_dotProduct_mulVec_of_posDef P hP

/-- The partition function of the positive definite quadratic action.  The reference measure is
Lebesgue measure and `K` is the covariance, so the precision in the action is `K⁻¹`.

Source: equation `eq:intro-quadratic-action-reprint` and the normalization formula following it in
`docs/Renormalization.md`. -/
theorem quadraticAction_partitionFunction [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef) :
    ∫ z : EuclideanSpace ℝ ι, Real.exp (-(quadraticAction K⁻¹ z)) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * K.det) := by
  simpa only [quadraticAction_def, det_nonsing_inv, Ring.inverse_eq_inv, div_inv_eq_mul] using
    integral_exp_neg_half_dotProduct_mulVec_of_posDef K⁻¹ hK.inv

/-- The normalized law of a positive definite quadratic action is Mathlib's multivariate Gaussian
with the corresponding covariance.  This is the centered case of
`ProbabilityTheory.multivariateGaussian_eq_tilted_volume`. -/
theorem quadraticAction_measure_eq_multivariateGaussian [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) :
    (volume : Measure (EuclideanSpace ℝ ι)).tilted (fun z => -(quadraticAction K⁻¹ z)) =
      multivariateGaussian 0 K := by
  simp only [multivariateGaussian_eq_tilted_volume 0 hK, sub_zero, quadraticAction_def]

end Renormalization

end

end
