/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Gaussian log-mean-exponential of a quadratic function

The Gaussian smoothing of a quadratic function by the log-mean-exponential with the weight `z` is
again a quadratic function: `a / 2 x² + C` becomes `a' / 2 x² + C'` with `a' = a / (1 - a z s²)`.

## Main results

* `ProbabilityTheory.integrable_and_integrable_exp_half_mul_sq`: integrability for `b < 1`.
* `ProbabilityTheory.logMeanExp_half_mul_sq_add_gaussianReal`: the formula for every weight `z` and
  every standard deviation `s` with `a z s² < 1`. For the weight `1` and `C = 0` this is
  `log_integral_exp_half_mul_sq_gaussianReal`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- The function `y ↦ b y² / 2` and its exponential are integrable for the standard
Gaussian law if `b < 1`. -/
theorem integrable_and_integrable_exp_half_mul_sq {b : ℝ} (hb : b < 1) :
    Integrable (fun y => b / 2 * y ^ 2) (gaussianReal 0 1) ∧
      Integrable (fun y => Real.exp (b / 2 * y ^ 2)) (gaussianReal 0 1) :=
  ⟨(TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _,
    integrable_exp_mul_sq_gaussianReal (by linarith)⟩

/-- **The log-mean-exponential of a quadratic function** of `x + s G`, where `G` is a standard
Gaussian variable, for a weight `z` with `a z s² < 1`. The first two parts state the integrability
of the function and of its exponential. -/
theorem logMeanExp_half_mul_sq_add_gaussianReal {a s z C x : ℝ} (h : a * z * s ^ 2 < 1) :
    Integrable (fun y => a / 2 * (x + s * y) ^ 2 + C) (gaussianReal 0 1) ∧
    Integrable (fun y => Real.exp (z * (a / 2 * (x + s * y) ^ 2 + C))) (gaussianReal 0 1) ∧
    logMeanExp (fun y => a / 2 * (x + s * y) ^ 2 + C) (gaussianReal 0 1) z =
      a / (1 - a * z * s ^ 2) / 2 * x ^ 2 + (if z = 0 then a * s ^ 2 / 2 else
        -(z⁻¹ * (Real.log (1 - a * z * s ^ 2) / 2))) + C := by
  have i1 := TauCeti.integrable_pow_gaussianReal 0 1 1
  have i2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have i3 : Integrable (fun y => a / 2 * (x + s * y) ^ 2) (gaussianReal 0 1) := by
    refine (((i2.const_mul (a / 2 * s ^ 2)).add (i1.const_mul (a * x * s))).add
      (integrable_const (a / 2 * x ^ 2))).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  have ie : Integrable (fun y => Real.exp (z * (a / 2 * (x + s * y) ^ 2 + C)))
      (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_sq_add_mul_gaussianReal (l := z * a / 2 * s ^ 2) (by linarith)
      (z * a * x * s)).const_mul (Real.exp (z * (a / 2 * x ^ 2 + C)))).congr
        (.of_forall fun y => ?_)
    simp only [← Real.exp_add]
    congr 1
    ring
  refine ⟨i3.add (integrable_const C), ie, ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [logMeanExp_zero, mul_zero, zero_mul, sub_zero, div_one, ite_true]
    rw [integral_add i3 (integrable_const C)]
    have e : ∫ y, a / 2 * (x + s * y) ^ 2 ∂gaussianReal 0 1 =
        ∫ y, (a / 2 * s ^ 2 * y ^ 2 + a * x * s * y ^ 1 + a / 2 * x ^ 2) ∂gaussianReal 0 1 :=
      integral_congr_ae (.of_forall fun y => by ring)
    rw [e, integral_add ((i2.const_mul _).fun_add (i1.const_mul _)) (integrable_const _),
      integral_add (i2.const_mul _) (i1.const_mul _)]
    have h1 : ∫ y, y ^ 1 ∂gaussianReal 0 1 = 0 := by simp
    simp only [integral_const_mul, integral_sq_gaussianReal_zero_one, h1, integral_const,
      probReal_univ, one_smul]
    ring
  · have h' : z * a * s ^ 2 < 1 := by linarith
    have ie' : Integrable (fun y => Real.exp (z * (a / 2 * (x + s * y) ^ 2)))
        (gaussianReal 0 1) := by
      refine (ie.mul_const (Real.exp (-(z * C)))).congr (.of_forall fun y => ?_)
      simp only [← Real.exp_add]
      congr 1
      ring
    rw [logMeanExp_add_const (fun h0 => absurd h0 hz) ie', logMeanExp_of_ne_zero hz,
      ite_eq_right hz]
    have := log_integral_exp_half_mul_sq_gaussianReal h' x
    simp only [← mul_assoc, ← mul_div_assoc] at this ⊢
    rw [this, mul_comm z a]
    field_simp
    ring

end ProbabilityTheory
