/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.LogDerivSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp

/-!
# Weak activations

This file studies the activation `f = log (1 + ε φ)` of the Ising perceptron for a bounded function
`φ` and a small number `ε`. The smoothing `log 𝔼 exp f(x + √(1 - t) Z)` is `log (1 + ε Φ x)` for
`Φ x = 𝔼 φ(x + √(1 - t) Z)`. So the second moments of its derivative, which appear in the
replica-symmetric equations and in the criterion for replica symmetry, are `ε² 𝔼 Φ'(√t Z)²` up to a
factor close to `1`. For the density `α = ε⁻²` they do not depend on `ε` in the limit `ε → 0`, and
the function `t ↦ 𝔼 Φ'(√t Z)²` can be prescribed by the choice of `φ`.

## Main results

* `SpinGlasses.oneJumpSecondMoment_log_one_add_mul_mem_Icc`: the bounds of the second moments, for
  all times `t` after the jump `c`.

## References

* No source is known for these statements.
-/

public section

open MeasureTheory ProbabilityTheory Set Function

namespace SpinGlasses

variable {φ : ℝ → ℝ} {ε κ s c t : ℝ}

variable (hφ : Measurable φ) (hκ : κ < 1) (hb : ∀ x, |ε * φ x| ≤ κ)
include hφ hκ hb

/-- The smoothing of `1 + ε φ` is `1 + ε Φ`, with values in `[1 - κ, 1 + κ]`. -/
theorem integral_exp_log_one_add_mul (s x : ℝ) :
    ∫ y, Real.exp (Real.log (1 + ε * φ (x + s * y))) ∂gaussianReal 0 1 =
        1 + ε * ∫ y, φ (x + s * y) ∂gaussianReal 0 1 ∧
      1 + ε * ∫ y, φ (x + s * y) ∂gaussianReal 0 1 ∈ Icc (1 - κ) (1 + κ) := by
  have hi : Integrable (fun y => ε * φ (x + s * y)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable κ (ae_of_all _ fun y => hb _)
  have h1 (y : ℝ) : 0 < 1 + ε * φ (x + s * y) := by linarith [(abs_le.1 (hb (x + s * y))).1]
  constructor
  · simp only [Real.exp_log (h1 _)]
    rw [integral_add (integrable_const _) hi, integral_const_mul]
    simp
  · have h := norm_integral_le_of_ae_norm_le (μ := gaussianReal 0 1)
      (f := fun y => ε * φ (x + s * y)) (ae_of_all _ fun y => hb _)
    rw [integral_const_mul] at h
    have h2 := abs_le.1 h
    constructor <;> linarith

/-- The derivative of the smoothed activation is `ε Φ' / (1 + ε Φ)`. -/
theorem deriv_log_integral_exp_log_one_add_mul
    (hd : Differentiable ℝ fun x => ∫ y, φ (x + s * y) ∂gaussianReal 0 1) (x : ℝ) :
    deriv (fun x => Real.log (∫ y, Real.exp (Real.log (1 + ε * φ (x + s * y)))
      ∂gaussianReal 0 1)) x = ε * deriv (fun x => ∫ y, φ (x + s * y) ∂gaussianReal 0 1) x /
        (1 + ε * ∫ y, φ (x + s * y) ∂gaussianReal 0 1) := by
  have h x := integral_exp_log_one_add_mul hφ hκ hb s x
  simp only [(h _).1]
  exact ((((hd x).hasDerivAt.const_mul ε).const_add 1).log
    (by linarith [(h x).2.1] : (0 : ℝ) < _).ne').deriv

/-- **The second moments of a weak activation.** Let `|ε φ| ≤ κ < 1` and
`Φ x = 𝔼 φ(x + √(1 - t) Z)`, and suppose that `Φ` is differentiable with a bounded derivative. For
`0 ≤ c ≤ t` the second moment at the time `t` of the activation `log (1 + ε φ)`, for the path with
the jump at `c`, is between `ε² 𝔼 Φ'(√t Z)² / (1 + κ)²` and `ε² 𝔼 Φ'(√t Z)² / (1 - κ)²`. -/
theorem oneJumpSecondMoment_log_one_add_mul_mem_Icc {D : ℝ} (hc : 0 ≤ c) (hct : c ≤ t)
    (hd : Differentiable ℝ fun x => ∫ y, φ (x + √(1 - t) * y) ∂gaussianReal 0 1)
    (hD : ∀ x, |deriv (fun x => ∫ y, φ (x + √(1 - t) * y) ∂gaussianReal 0 1) x| ≤ D) :
    oneJumpSecondMoment (fun x => Real.log (1 + ε * φ x)) 1 c t ∈
      Icc (ε ^ 2 * (∫ z, deriv (fun x => ∫ y, φ (x + √(1 - t) * y) ∂gaussianReal 0 1) (√t * z) ^ 2
          ∂gaussianReal 0 1) / (1 + κ) ^ 2)
        (ε ^ 2 * (∫ z, deriv (fun x => ∫ y, φ (x + √(1 - t) * y) ∂gaussianReal 0 1) (√t * z) ^ 2
          ∂gaussianReal 0 1) / (1 - κ) ^ 2) := by
  have hF x := integral_exp_log_one_add_mul hφ hκ hb √(1 - t) x
  have hdF := deriv_log_integral_exp_log_one_add_mul hφ hκ hb hd
  rw [oneJumpSecondMoment_eq_integral_tilted _ _ hct]
  simp only [hdF]
  simp only [(hF _).1]
  replace hF x := (hF x).2
  clear hdF
  set Φ := fun x => ∫ y, φ (x + √(1 - t) * y) ∂gaussianReal 0 1
  have eΦ x : ∫ y, φ (x + √(1 - t) * y) ∂gaussianReal 0 1 = Φ x := rfl
  simp only [eΦ] at hF ⊢
  have hm : Measurable Φ := hd.continuous.measurable
  have hm' : Measurable fun x => (ε * deriv Φ x) ^ 2 :=
    ((measurable_deriv Φ).const_mul ε).pow_const 2
  -- the two Gaussian variables have the sum `√t z`
  obtain ⟨h1, h2⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal hm' (x := 0)
    (a := √c) (b := √(t - c)) (c := √t) (by
      rw [Real.sq_sqrt (hc.trans hct), Real.sq_sqrt hc, Real.sq_sqrt (sub_nonneg.2 hct)]; ring)
    (.of_bound (hm'.comp (by fun_prop)).aestronglyMeasurable ((|ε| * D) ^ 2)
      (ae_of_all _ fun y => by
        rw [norm_pow, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)) 2))
  rw [← integral_prod _ h1] at h2
  simp only [zero_add] at h1 h2
  have hl : Measurable fun p : ℝ × ℝ => √c * p.1 + √(t - c) * p.2 := by fun_prop
  have h := integral_integral_div_sq_tilted_log_mem_Icc (sub_pos.2 hκ)
    (((hm.comp hl).const_mul ε).const_add 1) (fun p => hF _)
    (((measurable_deriv Φ).comp hl).const_mul ε) h1
  simp only [comp_apply] at h
  rw [h2] at h
  simpa only [mul_pow, integral_const_mul] using h

end SpinGlasses
