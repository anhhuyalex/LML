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
# The Gaussian average of `log (2 cosh (a z + b))` as an integral over the positive half-line

For a standard Gaussian `z`,
`𝔼 log (2 cosh (a z + b)) = 2 a / √(2 π) + J (2 b) + J (-2 b)`, where
`J c = 𝔼 [log (1 + exp (-(2 a z + c))); z > 0]`. The remaining integrands decay exponentially for
`a > 0`, which makes this form convenient for numerical bounds.

## Main results

* `integral_log_two_mul_cosh_mul_add_gaussianReal`: the formula above.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-- `log (2 cosh (a z + b))` is integrable for a standard Gaussian `z`. -/
theorem integrable_log_two_mul_cosh_mul_add_gaussianReal (a b : ℝ) :
    Integrable (fun z => log (2 * cosh (a * z + b))) (gaussianReal 0 1) := by
  simp_rw [log_two_mul_cosh]
  exact (integrable_const _).add (integrable_log_cosh_affine_gaussianReal a b)

/-- `log (1 + exp (-(a z + b)))` is integrable for a standard Gaussian `z`. -/
theorem integrable_log_one_add_exp_neg_mul_add_gaussianReal (a b : ℝ) :
    Integrable (fun z => log (1 + exp (-(a * z + b)))) (gaussianReal 0 1) := by
  have h1 : Integrable (fun z : ℝ => a / 2 * z + b / 2) (gaussianReal 0 1) :=
    ((by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
      Integrable (fun z : ℝ => z) (gaussianReal 0 1)).const_mul _).add (integrable_const _)
  refine ((integrable_log_two_mul_cosh_mul_add_gaussianReal (a / 2) (b / 2)).sub h1).congr
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Pi.sub_apply, ← log_one_add_exp_neg_two_mul,
    show 2 * (a / 2 * z + b / 2) = a * z + b by ring]

/-- **The Gaussian average of `log (2 cosh (a z + b))`** as an integral over the positive
half-line: it is `2 a / √(2 π) + J (2 b) + J (-2 b)` for
`J c = 𝔼 [log (1 + exp (-(2 a z + c))); z > 0]`. -/
theorem integral_log_two_mul_cosh_mul_add_gaussianReal (a b : ℝ) :
    ∫ z, log (2 * cosh (a * z + b)) ∂gaussianReal 0 1 =
      2 * a * (√(2 * π))⁻¹ +
        ((∫ z in Ioi 0, log (1 + exp (-(2 * a * z + 2 * b))) ∂gaussianReal 0 1) +
          ∫ z in Ioi 0, log (1 + exp (-(2 * a * z + -(2 * b)))) ∂gaussianReal 0 1) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h1 (c : ℝ) : Integrable (fun z : ℝ => a * z + c) (gaussianReal 0 1) :=
    (hz.const_mul _).add (integrable_const _)
  have h0 : ∫ z in Ioi 0, z ∂gaussianReal 0 1 = (√(2 * π))⁻¹ := by
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_Ici_id_gaussianReal]
    simp
  have e (c : ℝ) : ∫ z in Ioi 0, log (1 + exp (-(2 * a * z + 2 * c))) ∂gaussianReal 0 1 =
      (∫ z in Ioi 0, log (2 * cosh (a * z + c)) ∂gaussianReal 0 1) -
        (a * (√(2 * π))⁻¹ + (gaussianReal 0 1).real (Ioi 0) * c) := by
    have h2 : ∫ z in Ioi 0, (a * z + c) ∂gaussianReal 0 1 =
        a * (√(2 * π))⁻¹ + (gaussianReal 0 1).real (Ioi 0) * c := by
      rw [integral_add (hz.const_mul a).integrableOn (integrable_const c).integrableOn,
        integral_const_mul, h0, setIntegral_const, smul_eq_mul]
    rw [← h2, ← integral_sub
      (integrable_log_two_mul_cosh_mul_add_gaussianReal a c).integrableOn (h1 c).integrableOn]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [← log_one_add_exp_neg_two_mul, mul_add, mul_assoc]
  have hi := integrable_log_two_mul_cosh_mul_add_gaussianReal a
  have hc (z : ℝ) : cosh (a * -z + b) = cosh (a * z + -b) := by rw [← cosh_neg]; ring_nf
  rw [← mul_neg, e, e, integral_eq_setIntegral_Ioi_add_neg (measure_singleton 0) (hi b)]
  simp_rw [hc]
  rw [integral_add (hi b).integrableOn (hi (-b)).integrableOn]
  ring

end ProbabilityTheory
