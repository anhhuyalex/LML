/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.HalfLineFolding
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Gaussian average of `log (2 cosh (a z))` as an integral over the positive half-line

For a standard Gaussian `z`,
`𝔼 log (2 cosh (a z)) = 2 a / √(2 π) + 2 𝔼 [log (1 + exp (-2 a z)); z > 0]`.
The remaining integrand is small and decays exponentially for `a > 0`, which makes this form
convenient for numerical bounds.

## Main results

* `integral_log_two_mul_cosh_mul_gaussianReal`: the formula above.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-- `log (2 cosh (a z))` is integrable for a standard Gaussian `z`. -/
theorem integrable_log_two_mul_cosh_mul_gaussianReal (a : ℝ) :
    Integrable (fun z => log (2 * cosh (a * z))) (gaussianReal 0 1) := by
  simp_rw [log_two_mul_cosh]
  exact (integrable_const _).add (by simpa using integrable_log_cosh_affine_gaussianReal a 0)

/-- `log (1 + exp (-a z))` is integrable for a standard Gaussian `z`. -/
theorem integrable_log_one_add_exp_neg_mul_gaussianReal (a : ℝ) :
    Integrable (fun z => log (1 + exp (-(a * z)))) (gaussianReal 0 1) := by
  have h1 : Integrable (fun z : ℝ => a / 2 * z) (gaussianReal 0 1) :=
    (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
      Integrable (fun z : ℝ => z) (gaussianReal 0 1)).const_mul _
  refine ((integrable_log_two_mul_cosh_mul_gaussianReal (a / 2)).sub h1).congr
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Pi.sub_apply, ← log_one_add_exp_neg_two_mul, show 2 * (a / 2 * z) = a * z by ring]

/-- **The Gaussian average of `log (2 cosh (a z))`** as an integral over the positive half-line:
`𝔼 log (2 cosh (a z)) = 2 a / √(2 π) + 2 𝔼 [log (1 + exp (-2 a z)); z > 0]`. -/
theorem integral_log_two_mul_cosh_mul_gaussianReal (a : ℝ) :
    ∫ z, log (2 * cosh (a * z)) ∂gaussianReal 0 1 =
      2 * a * (√(2 * π))⁻¹ +
        2 * ∫ z in Ioi 0, log (1 + exp (-(2 * a * z))) ∂gaussianReal 0 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : Integrable (fun z : ℝ => a * z) (gaussianReal 0 1) :=
    (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
      Integrable (fun z : ℝ => z) (gaussianReal 0 1)).const_mul _
  have e (z : ℝ) : log (1 + exp (-(2 * a * z))) = log (2 * cosh (a * z)) - a * z := by
    rw [mul_assoc, log_one_add_exp_neg_two_mul]
  have h0 : ∫ z in Ioi 0, z ∂gaussianReal 0 1 = (√(2 * π))⁻¹ := by
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_Ici_id_gaussianReal]
    simp
  rw [integral_eq_two_mul_setIntegral_Ioi_of_even (measure_singleton 0)
    (fun z => by rw [mul_neg, cosh_neg]) (integrable_log_two_mul_cosh_mul_gaussianReal a)]
  simp_rw [e]
  rw [integral_sub (integrable_log_two_mul_cosh_mul_gaussianReal a).integrableOn h1.integrableOn,
    integral_const_mul, h0]
  ring

end ProbabilityTheory
