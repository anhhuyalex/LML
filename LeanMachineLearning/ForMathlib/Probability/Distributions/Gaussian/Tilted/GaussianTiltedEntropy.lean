/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.GibbsVariational
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Basic
public import TauCeti.Probability.Concentration.Poincare.RelativeEntropy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The entropy of a tilted Gaussian measure

Let `γ` be the standard Gaussian law on `ℝ` and `ν = γ.tilted F` for a function `F` with a bounded
derivative. The relative entropy of `ν` is `∫ F dν - log ∫ exp F dγ`. This file bounds it from both
sides by the derivative of `F`:
`(∫ F' dν)² / 2 ≤ ∫ F dν - log ∫ exp F dγ ≤ (∫ F'² dν) / 2`.
The upper bound is the logarithmic Sobolev inequality. The lower bound is the Gibbs variational
principle with a linear function, because `∫ y dν = ∫ F' dν`.

## Main results

* `ProbabilityTheory.integrable_tilted_gaussianReal_of_isBigO_pow`: a function of polynomial growth
  is integrable for `ν`.
* `ProbabilityTheory.integral_id_tilted_gaussianReal`: the mean of a tilted Gaussian measure.
* `ProbabilityTheory.sq_integral_deriv_tilted_le`,
  `ProbabilityTheory.integral_tilted_sub_log_integral_exp_le`: the two bounds.
-/

@[expose] public section

open MeasureTheory Filter Topology InformationTheory

namespace ProbabilityTheory

variable {F : ℝ → ℝ} {D : ℝ}

/-- The exponential of a function with a bounded derivative is integrable. -/
theorem integrable_exp_gaussianReal_of_abs_deriv_le (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) : Integrable (fun y => Real.exp (F y)) (gaussianReal 0 1) := by
  simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO hF.continuous.measurable
    (hF.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs 1 0 1

/-- A function of polynomial growth is integrable for a Gaussian measure that is tilted by a
function with a bounded derivative. -/
theorem integrable_tilted_gaussianReal_of_isBigO_pow (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) {G : ℝ → ℝ} (hG : Measurable G) {k : ℕ}
    (hO : G =O[⊤] fun x => (1 + |x|) ^ k) : Integrable G ((gaussianReal 0 1).tilted F) := by
  have hFO := (hF.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hFm := hF.continuous.measurable
  obtain ⟨C, hC, h⟩ := hO.exists_nonneg
  have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO (U := fun x => F x + k * (1 + |x|))
    (by fun_prop) (hFO.add ((Asymptotics.isBigO_refl _ _).const_mul_left _)) 1 0 1
  rw [integrable_tilted_iff (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)]
  refine (hi.const_mul C).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun y => ?_)
  have h1 : (1 + |y|) ^ k ≤ Real.exp (k * (1 + |y|)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 + |y|)]) k
  have h2 : |G y| ≤ C * (1 + |y|) ^ k := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ 1 + |y|)] using Filter.eventually_top.1 h.bound y
  rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  simp only [one_mul, zero_add, Real.exp_add (F y), mul_left_comm C]
  gcongr
  exact h2.trans (by gcongr)

/-- A function of linear growth is integrable for a Gaussian measure that is tilted by a function
with a bounded derivative. -/
theorem integrable_tilted_gaussianReal_of_isBigO (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) {G : ℝ → ℝ} (hG : Measurable G)
    (hO : G =O[⊤] fun x => 1 + |x|) : Integrable G ((gaussianReal 0 1).tilted F) :=
  integrable_tilted_gaussianReal_of_isBigO_pow hF hD hG (k := 1) (by simpa using hO)

/-- **The mean of a tilted Gaussian measure** is the mean of the derivative of the exponent. -/
theorem integral_id_tilted_gaussianReal (hF : Differentiable ℝ F) (hD : ∀ x, |deriv F x| ≤ D) :
    ∫ y, y ∂(gaussianReal 0 1).tilted F = ∫ y, deriv F y ∂(gaussianReal 0 1).tilted F := by
  have h1 := integrable_tilted_gaussianReal_of_isBigO hF hD measurable_id
    LipschitzWith.id.isBigO_one_add_abs
  have h2 := integrable_tilted_gaussianReal_of_isBigO hF hD (measurable_deriv F)
    (isBigO_one_add_abs_of_forall_abs_le hD)
  rw [integrable_tilted_iff (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)] at h1 h2
  have h := integral_id_smul_gaussianReal_eq 1 (F := fun y => Real.exp (F y))
    (F' := fun y => Real.exp (F y) * deriv F y) (fun y => (hF y).hasDerivAt.exp)
    (by simpa only [smul_eq_mul, id, mul_comm] using h1) (by simpa only [smul_eq_mul] using h2)
  simp only [integral_tilted, smul_eq_mul, NNReal.coe_one, one_mul, div_mul_eq_mul_div,
    integral_div] at h ⊢
  rw [← h]
  simp only [mul_comm]

/-- **The lower bound of the entropy:** the entropy of `γ.tilted F` is at least half of the square
of the mean of `F'`. -/
theorem sq_integral_deriv_tilted_le (hF : Differentiable ℝ F) (hD : ∀ x, |deriv F x| ≤ D) :
    (∫ y, deriv F y ∂(gaussianReal 0 1).tilted F) ^ 2 / 2 ≤
      ∫ y, F y ∂(gaussianReal 0 1).tilted F -
        Real.log (∫ y, Real.exp (F y) ∂gaussianReal 0 1) := by
  set b := ∫ y, deriv F y ∂(gaussianReal 0 1).tilted F with hb
  have hFi := integrable_tilted_gaussianReal_of_isBigO hF hD hF.continuous.measurable
    (hF.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hbi : Integrable (fun y => b * y) ((gaussianReal 0 1).tilted F) :=
    (integrable_tilted_gaussianReal_of_isBigO hF hD measurable_id
      LipschitzWith.id.isBigO_one_add_abs).const_mul b
  have h := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp
    (integrable_exp_gaussianReal_of_abs_deriv_le hF hD) (a := fun y => b * y - F y)
    (by simpa only [add_sub_cancel] using integrable_exp_mul_gaussianReal b) (hbi.sub hFi)
  simp only [add_sub_cancel] at h
  rw [integral_sub hbi hFi] at h
  have h2 : Real.log (∫ y, Real.exp (b * y) ∂gaussianReal 0 1) = b ^ 2 / 2 := by
    have := mgf_gaussianReal (μ := 0) (v := 1) (X := id) (p := gaussianReal 0 1) (by simp) b
    simp only [mgf, id] at this
    rw [this, Real.log_exp]
    simp
  rw [integral_const_mul, integral_id_tilted_gaussianReal hF hD, ← hb, h2] at h
  linarith [sq b]

/-- **The upper bound of the entropy:** the entropy of `γ.tilted F` is at most half of the mean of
`F'²`. This is the logarithmic Sobolev inequality. -/
theorem integral_tilted_sub_log_integral_exp_le (hF : ContDiff ℝ 1 F)
    (hD : ∀ x, |deriv F x| ≤ D) :
    ∫ y, F y ∂(gaussianReal 0 1).tilted F -
        Real.log (∫ y, Real.exp (F y) ∂gaussianReal 0 1) ≤
      (∫ y, deriv F y ^ 2 ∂(gaussianReal 0 1).tilted F) / 2 := by
  have hd := hF.differentiable one_ne_zero
  have he := integrable_exp_gaussianReal_of_abs_deriv_le hd hD
  have := isProbabilityMeasure_tilted he
  have hFi := integrable_tilted_gaussianReal_of_isBigO hd hD hd.continuous.measurable
    (hd.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have h2 : Integrable (fun y => deriv F y ^ 2) ((gaussianReal 0 1).tilted F) :=
    .of_bound ((measurable_deriv F).pow_const 2).aestronglyMeasurable (D ^ 2)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD y) 2)
  have h := TauCeti.Probability.logSobolevInequality_gaussianReal_zero_one.klDiv_tilted_le hF he
  have e : ∫⁻ y, ‖gradient F y‖ₑ ^ 2 ∂(gaussianReal 0 1).tilted F =
      ENNReal.ofReal (∫ y, deriv F y ^ 2 ∂(gaussianReal 0 1).tilted F) := by
    rw [ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun y => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [gradient_eq_deriv', Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [e, ← ENNReal.ofReal_mul (by norm_num)] at h
  have h3 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num)
    (integral_nonneg fun y => sq_nonneg _)) h
  rw [toReal_klDiv_of_measure_eq (tilted_absolutelyContinuous _ F) (by simp)] at h3
  linarith [integral_tilted_sub_integral_llr_tilted he hFi]

end ProbabilityTheory
