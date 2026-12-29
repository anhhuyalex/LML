/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp

/-!
# Gaussian averages of `tanh`, `tanh²` and `log cosh` at a large mean

For `Y = t z + a` with `z` standard Gaussian, `𝔼 e^{-2 Y} = e^{2 t² - 2 a}`. This bounds the
distance from `𝔼 tanh Y`, `𝔼 tanh² Y` and `𝔼 log cosh Y` to their values `1`, `1` and
`a - log 2` at `a = ∞`, for all real `t` and `a`.
-/

public section

open MeasureTheory

namespace Real

/-- `1 - tanh y ≤ 2 e^{-2 y}` for all real `y`. -/
theorem one_sub_tanh_le_two_mul_exp_neg (y : ℝ) : 1 - tanh y ≤ 2 * exp (-2 * y) := by
  have h1 : 1 - tanh y = exp (-y) / cosh y := by
    rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh, sub_div, div_self (cosh_pos y).ne']
  have h2 : exp (-2 * y) = exp (-y) * exp (-y) := by
    rw [← exp_add]
    ring_nf
  rw [h1, h2, div_le_iff₀ (cosh_pos y), cosh_eq]
  have h3 : exp (-y) * exp y = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  calc exp (-y) = exp (-y) * (exp (-y) * exp y) := by rw [h3, mul_one]
    _ ≤ exp (-y) * (exp (-y) * exp y) + exp (-y) * exp (-y) * exp (-y) :=
        le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- `y - log 2 ≤ log cosh y ≤ y - log 2 + e^{-2 y}` for all real `y`. -/
theorem log_cosh_mem_Icc (y : ℝ) :
    log (cosh y) ∈ Set.Icc (y - log 2) (y - log 2 + exp (-2 * y)) := by
  have h1 : cosh y = exp y / 2 * (1 + exp (-2 * y)) := by
    have : exp (-y) = exp y * exp (-2 * y) := by
      rw [← exp_add]
      ring_nf
    rw [cosh_eq, this]
    ring
  have h2 : 0 < 1 + exp (-2 * y) := by positivity
  have h3 : log (cosh y) = y - log 2 + log (1 + exp (-2 * y)) := by
    rw [h1, log_mul (by positivity) h2.ne', log_div (exp_pos y).ne' two_ne_zero, log_exp]
  have h4 := log_le_sub_one_of_pos h2
  have h5 : 0 ≤ log (1 + exp (-2 * y)) := log_nonneg (by linarith [exp_pos (-2 * y)])
  exact ⟨by linarith, by linarith⟩

end Real

namespace ProbabilityTheory

/-- `𝔼 e^{-2 (t z + a)} = e^{2 t² - 2 a}`, with integrability. -/
private theorem integral_exp_neg_two_mul_add (t a : ℝ) :
    Integrable (fun z => Real.exp (-2 * (t * z + a))) (gaussianReal 0 1) ∧
      ∫ z, Real.exp (-2 * (t * z + a)) ∂gaussianReal 0 1 = Real.exp (2 * t ^ 2 - 2 * a) := by
  have h1 : (fun z => Real.exp (-2 * (t * z + a))) =
      fun z => Real.exp (-2 * a) * Real.exp (-2 * t * z) := by
    funext z
    rw [← Real.exp_add]
    ring_nf
  rw [h1]
  refine ⟨(integrable_exp_mul_gaussianReal (-2 * t)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_gaussianReal_zero_one, ← Real.exp_add]
  ring_nf

/-- **Averages at a large mean**: with `δ = e^{2 t² - 2 a}`, `𝔼 tanh Y ≥ 1 - 2 δ`,
`𝔼 tanh² Y ≥ 1 - 4 δ` and `𝔼 log cosh Y ∈ [a - log 2, a - log 2 + δ]` for `Y = t z + a`. -/
theorem integral_tanh_logCosh_large_mean (t a : ℝ) :
    1 - 2 * Real.exp (2 * t ^ 2 - 2 * a) ≤ ∫ z, Real.tanh (t * z + a) ∂gaussianReal 0 1 ∧
      1 - 4 * Real.exp (2 * t ^ 2 - 2 * a) ≤ ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 ∧
      ∫ z, Real.log (Real.cosh (t * z + a)) ∂gaussianReal 0 1 ∈
        Set.Icc (a - Real.log 2) (a - Real.log 2 + Real.exp (2 * t ^ 2 - 2 * a)) := by
  obtain ⟨hi, he⟩ := integral_exp_neg_two_mul_add t a
  have h1 : Integrable (fun z => Real.tanh (t * z + a)) (gaussianReal 0 1) := by
    simpa using integrable_tanh_pow_mul_add_gaussianReal 1 t a
  have h2 := integrable_tanh_pow_mul_add_gaussianReal 2 t a
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have hta : Integrable (fun z => t * z + a) (gaussianReal 0 1) :=
    (hid.const_mul t).add (integrable_const a)
  have hlin : Integrable (fun z => t * z + a - Real.log 2) (gaussianReal 0 1) :=
    hta.sub (integrable_const _)
  have hlin' : ∫ z, (t * z + a - Real.log 2) ∂gaussianReal 0 1 = a - Real.log 2 := by
    rw [integral_sub hta (integrable_const _),
      integral_add (hid.const_mul t) (integrable_const a), integral_const_mul,
      integral_id_gaussianReal]
    simp
  have hlog : Integrable (fun z => Real.log (Real.cosh (t * z + a))) (gaussianReal 0 1) :=
    integrable_log_cosh_affine_gaussianReal t a
  have key (c : ℝ) {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1))
      (hle : ∀ z, 1 - c * Real.exp (-2 * (t * z + a)) ≤ f z) :
      1 - c * Real.exp (2 * t ^ 2 - 2 * a) ≤ ∫ z, f z ∂gaussianReal 0 1 := by
    refine le_of_eq_of_le ?_ (integral_mono ((integrable_const 1).sub (hi.const_mul c)) hf hle)
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const 1) (hi.const_mul c), integral_const_mul, he]
    simp
  refine ⟨key 2 h1 fun z => ?_, key 4 h2 fun z => ?_, ?_, ?_⟩
  · linarith [Real.one_sub_tanh_le_two_mul_exp_neg (t * z + a)]
  · have e1 := Real.one_sub_tanh_le_two_mul_exp_neg (t * z + a)
    linarith [sq_nonneg (Real.tanh (t * z + a) - 1)]
  · rw [← hlin']
    exact integral_mono hlin hlog fun z => (Real.log_cosh_mem_Icc _).1
  · rw [← hlin', ← he, ← integral_add hlin hi]
    exact integral_mono hlog (hlin.add hi) fun z => (Real.log_cosh_mem_Icc _).2

end ProbabilityTheory
