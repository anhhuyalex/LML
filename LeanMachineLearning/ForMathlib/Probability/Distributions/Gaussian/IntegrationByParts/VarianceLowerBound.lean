/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# A lower bound for the variance of a function of a Gaussian vector

Let `(W, X)` be a Gaussian vector, where `W` is real and centered, and `X` has values in a separable
Banach space. Integration by parts and the Cauchy–Schwarz inequality give
`(E [DF(X) (E [W • X])])² ≤ Var W · Var F(X)`. For a standard Gaussian vector `X` and
`W = ⟪v, X⟫`, this is `(E [DF(X) v])² ≤ ‖v‖² Var F(X)`, a counterpart of the Poincaré inequality.

## Main results

* `ProbabilityTheory.sq_integral_fderiv_apply_le_variance_mul_variance`: the lower bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.11(c).
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **A lower bound for the variance of a function of a Gaussian vector** (van Handel,
Problem 8.11(c), in a separable Banach space): if `(W, X)` is Gaussian and `W` is real and centered,
then `(E [DF(X) (E [W • X])])² ≤ Var W · Var F(X)`. -/
theorem sq_integral_fderiv_apply_le_variance_mul_variance {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {W : Ω → ℝ} {X : Ω → E}
    (hWX : HasGaussianLaw (fun ω => (W ω, X ω)) P) (hW : ∫ ω, W ω ∂P = 0) {F : E → ℝ}
    (hF : Differentiable ℝ F) (hF2 : MemLp (fun ω => F (X ω)) 2 P)
    (hF' : Integrable (fun ω => fderiv ℝ F (X ω) (∫ ω', W ω' • X ω' ∂P)) P) :
    (∫ ω, fderiv ℝ F (X ω) (∫ ω', W ω' • X ω' ∂P) ∂P) ^ 2 ≤
      Var[W; P] * Var[fun ω => F (X ω); P] := by
  have hP := hWX.isProbabilityMeasure
  have hW2 : MemLp W 2 P := hWX.fst.memLp_two
  refine le_of_eq_of_le ?_ (TauCeti.sq_covariance_le_variance_mul_variance hW2 hF2)
  have h1 := integral_smul_comp_eq_integral_fderiv_apply_of_integrable hWX hW hF
    (hW2.integrable_mul hF2) hF'
  rw [← h1, covariance_eq_sub hW2 hF2]
  rw [hW, zero_mul, sub_zero]
  rfl

end ProbabilityTheory
