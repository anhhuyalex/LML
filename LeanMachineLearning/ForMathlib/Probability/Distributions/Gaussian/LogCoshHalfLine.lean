/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Gaussian average of `log (2 cosh (a z))` as an integral over the positive half-line

For a standard Gaussian `z`,
`𝔼 log (2 cosh (a z)) = 2 a / √(2 π) + 2 𝔼 [log (1 + exp (-2 a z)); z > 0]`.
The remaining integrand is small and decays exponentially for `a > 0`, which makes this form
convenient for numerical bounds.

## Main results

* `integral_eq_two_mul_setIntegral_Ioi_of_even`: an even function and a symmetric measure.
* `log_one_add_exp_neg_two_mul`: `log (1 + exp (-2 x)) = log (2 cosh x) - x`.
* `integral_log_two_mul_cosh_mul_gaussianReal`: the formula above.
-/

public section

open MeasureTheory Real Set

/-- The integral of an even function for a symmetric measure without an atom at `0` is twice the
integral over the positive half-line. -/
theorem integral_eq_two_mul_setIntegral_Ioi_of_even {μ : Measure ℝ} [μ.IsNegInvariant]
    (h0 : μ {0} = 0) {f : ℝ → ℝ} (hf : f.Even) (hi : Integrable f μ) :
    ∫ x, f x ∂μ = 2 * ∫ x in Ioi 0, f x ∂μ := by
  have e : ∫ x in Iic 0, f x ∂μ = ∫ x in Ioi 0, f x ∂μ := by
    rw [setIntegral_congr_set (Iio_ae_eq_Iic' h0).symm,
      ← (Measure.measurePreserving_neg μ).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iio 0)]
    simp only [neg_preimage, Set.neg_Iio, neg_zero, hf _]
  rw [← integral_add_compl measurableSet_Iic hi (s := Iic 0), compl_Iic, e, two_mul]

/-- `log (1 + exp (-2 x))` is the difference between `log (2 cosh x)` and `x`. -/
theorem Real.log_one_add_exp_neg_two_mul (x : ℝ) :
    log (1 + exp (-(2 * x))) = log (2 * cosh x) - x := by
  have h : 2 * cosh x = exp x * (1 + exp (-(2 * x))) := by
    rw [cosh_eq, mul_add, mul_one, ← exp_add, show x + -(2 * x) = -x by ring]
    ring
  rw [h, log_mul (exp_pos _).ne' (by positivity), log_exp, add_sub_cancel_left]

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
