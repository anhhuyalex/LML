/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhLargeMean
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldSecondMomentOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise

/-!
# The order of the second moments needs an even function

Let `ρ p` be the second moments of the derivatives of the Parisi recursion of a step path. For an
even convex terminal function, `ρ p` decreases if a later value of the path increases
(`SpinGlasses.stepPathDerivSecondMoment_le_of_eq_off`). This file shows that the theorem is false
without the assumption that the function is even.

The terminal function is `f x = log cosh (3 x + s) - 2 x` with `s = 6 + log 5 / 2`. It is convex,
and its first two derivatives are bounded. For one interval, the total variance `1` and a standard
Gaussian variable `g`,

* the constant path `0` has `ρ 0 = (𝔼 f'(g) exp f(g) / 𝔼 exp f(g)) ^ 2`, which is `0` by the choice
  of `s`;
* the constant path `1` has `ρ 0 = (𝔼 f'(g)) ^ 2`, which is positive.

So `ρ 0` increases if the value of the path increases from `0` to `1`.

## Main results

* `SpinGlasses.exists_convex_stepPathDerivSecondMoment_lt`

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Eq. (3.13).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- The terminal function of the counterexample. -/
local notation "g[" s "]" => fun x : ℝ => Real.log (Real.cosh (3 * x + s)) - 2 * x

/-- The first two derivatives of `log cosh (3 x + s) - 2 x`. -/
private theorem hasDerivAt_log_cosh_sub (s x : ℝ) :
    HasDerivAt g[s] (3 * Real.tanh (3 * x + s) - 2) x ∧
      HasDerivAt (fun x => 3 * Real.tanh (3 * x + s) - 2)
        (9 * (1 - Real.tanh (3 * x + s) ^ 2)) x := by
  have h : HasDerivAt (fun x : ℝ => 3 * x + s) 3 x := by
    simpa using ((hasDerivAt_id x).const_mul 3).add_const s
  constructor
  · refine ((h.cosh.log (Real.cosh_pos _).ne').sub ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  · exact ((((Real.hasDerivAt_tanh_one_sub_sq _).comp x h).const_mul 3).sub_const 2).congr_deriv
      (by ring)

private theorem deriv_log_cosh_sub (s : ℝ) :
    deriv g[s] = fun x => 3 * Real.tanh (3 * x + s) - 2 :=
  funext fun x => (hasDerivAt_log_cosh_sub s x).1.deriv

private theorem abs_deriv_log_cosh_sub_le (s x : ℝ) : |deriv g[s] x| ≤ 5 := by
  rw [deriv_log_cosh_sub]
  have h := abs_le.1 (Real.abs_tanh_lt_one (3 * x + s)).le
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The mean of the exponential** for the shift `s` of the counterexample. -/
private theorem integral_exp_log_cosh_sub (x : ℝ) {s : ℝ} (hs : s = 6 + Real.log 5 / 2) :
    ∫ y, Real.exp (Real.log (Real.cosh (3 * (x + y) + s)) - 2 * (x + y)) ∂gaussianReal 0 1 =
      Real.exp (s + 1 / 2) / 2 * (Real.exp x + Real.exp (-(5 * x)) / 5) := by
  have h5 : Real.exp (-s + 25 / 2) = Real.exp (s + 1 / 2) / 5 := by
    rw [show s + 1 / 2 = -s + 25 / 2 + Real.log 5 by rw [hs]; ring, Real.exp_add _ (Real.log 5),
      Real.exp_log (by norm_num), mul_div_cancel_right₀ _ (by norm_num)]
  have hi (t : ℝ) : Integrable (fun y => Real.exp (t * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal t
  have e (y : ℝ) : Real.exp (Real.log (Real.cosh (3 * (x + y) + s)) - 2 * (x + y)) =
      Real.exp (x + s) / 2 * Real.exp (1 * y) +
        Real.exp (-(5 * x) - s) / 2 * Real.exp (-5 * y) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (Real.cosh_pos _), Real.cosh_eq]
    simp only [add_div, add_mul, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  simp only [e]
  rw [integral_add ((hi 1).const_mul _) ((hi (-5)).const_mul _)]
  simp only [integral_const_mul, integral_exp_mul_gaussianReal_zero_one]
  calc _ = Real.exp (s + 1 / 2) / 2 * Real.exp x +
        Real.exp (-s + 25 / 2) / 2 * Real.exp (-(5 * x)) := by
        simp only [div_mul_eq_mul_div, ← Real.exp_add]
        ring_nf
    _ = _ := by rw [h5]; ring

/-- **At the constant path `0`** the second moment of the level `0` is `0`. -/
private theorem stepPathDerivSecondMoment_log_cosh_sub_zero {s : ℝ}
    (hs : s = 6 + Real.log 5 / 2) :
    stepPathDerivSecondMoment g[s] 1 1 (fun p => p) κ[0] 0 = 0 := by
  have hd : HasDerivAt (fun x : ℝ =>
      Real.log (Real.exp (s + 1 / 2) / 2 * (Real.exp x + Real.exp (-(5 * x)) / 5))) 0 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -(5 * x)) (-5) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 5 |>.fun_neg
    refine ((((Real.hasDerivAt_exp 0).add (h1.exp.div_const 5)).const_mul
      (Real.exp (s + 1 / 2) / 2)).log (ne_of_gt ?_)).congr_deriv ?_
    · simp only [Pi.add_apply]
      positivity
    · simp
  rw [stepPathDerivSecondMoment_def, parisiDerivSecondMoment_zero,
    parisiRecursion_succ_of_eq_zero _ _ _ (by simp),
    parisiRecursion_one_of_weight_eq_one _ (by simp)]
  simp only [zero_add, Function.update_self, one_ne_zero, ite_false, sub_zero, Real.sqrt_one,
    one_mul, integral_exp_log_cosh_sub _ hs, hd.deriv]
  norm_num

/-- `𝔼 tanh (3 g + s) > 2 / 3` for `s ≥ 6`. -/
private theorem two_thirds_lt_integral_tanh {s : ℝ} (hs : 6 ≤ s) :
    2 / 3 < ∫ y, Real.tanh (3 * y + s) ∂gaussianReal 0 1 := by
  have hb (y : ℝ) : 1 - 2 * Real.exp (-4) * Real.exp (-2 * y) ≤ Real.tanh (3 * y + s) := by
    rcases le_or_gt 0 (3 * y + s) with h | h
    · have h1 := Real.one_sub_tanh_le_two_mul_exp_neg (3 * y + s)
      have h2 : Real.exp (-2 * (3 * y + s)) ≤ Real.exp (-4) * Real.exp (-2 * y) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      linarith
    · have h1 := (abs_lt.1 (Real.abs_tanh_lt_one (3 * y + s))).1
      have h2 : 1 ≤ Real.exp (-4) * Real.exp (-2 * y) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith
      linarith
  have hi : Integrable (fun y => Real.exp (-2 * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-2)
  have h2 : 6 < Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc (2 / 3 : ℝ) < 1 - 2 * Real.exp (-2) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, lt_sub_comm, div_lt_iff₀ (Real.exp_pos 2)]
        linarith
    _ = ∫ y, 1 - 2 * Real.exp (-4) * Real.exp (-2 * y) ∂gaussianReal 0 1 := by
        rw [integral_sub (integrable_const _) (hi.const_mul _)]
        simp only [integral_const_mul, integral_exp_mul_gaussianReal_zero_one]
        rw [mul_assoc, ← Real.exp_add]
        norm_num
    _ ≤ _ := integral_mono ((integrable_const _).sub (hi.const_mul _))
        (.of_bound (by fun_prop) 1 (ae_of_all _ fun y => (Real.abs_tanh_lt_one _).le)) hb

/-- **At the constant path `1`** the second moment of the level `0` is positive. -/
private theorem stepPathDerivSecondMoment_log_cosh_sub_one_pos {s : ℝ} (hs : 6 ≤ s) :
    0 < stepPathDerivSecondMoment g[s] 1 1 (fun p => p) κ[1] 0 := by
  have hL :=
    Differentiable.lipschitzWith_of_abs_deriv_le
      (fun x => (hasDerivAt_log_cosh_sub s x).1.differentiableAt) (abs_deriv_log_cosh_sub_le s)
  have hd := hasDerivAt_logMeanExp_comp_add (U := g[s]) (Z := fun y : ℝ => y) (t := 0) (x := 0)
    (μ := gaussianReal 0 1) (fun x => (hasDerivAt_log_cosh_sub s x).1.differentiableAt)
    (abs_deriv_log_cosh_sub_le s) aemeasurable_id'
    (fun _ => by simpa using hL.integrable_comp_add_mul_gaussianReal 0 1)
    (by simp)
  have ht : Integrable (fun y => Real.tanh (3 * y + s)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun y => (Real.abs_tanh_lt_one _).le)
  have hm := two_thirds_lt_integral_tanh hs
  simp only [zero_mul, tilted_const, deriv_log_cosh_sub, zero_add] at hd
  rw [integral_sub (ht.const_mul 3) (integrable_const _), integral_const_mul] at hd
  rw [stepPathDerivSecondMoment_def, parisiDerivSecondMoment_zero]
  have e : parisiRecursion g[s] (1 + 1) (fun p => p)
      (fun p => √(Function.update κ[1] (1 + 1) 1 (p + 1) - κ[1] p)) =
        fun x => logMeanExp (fun y => g[s] (x + y)) (gaussianReal 0 1) 0 := funext fun x => by
    simp [parisiRecursion_succ, parisiRecursion_zero]
  rw [e, hd.deriv]
  refine sq_pos_of_pos ?_
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- **The order of the second moments fails without evenness.** There are a convex function `f` with
bounded first and second derivatives and two step paths with one interval, whose only values are `0`
and `1`, such that the second moment of the level `0` for the total variance `1` is strictly larger
at the path with the larger value. So `stepPathDerivSecondMoment_le_of_eq_off` is false if the
hypothesis `f.Even` is removed. -/
theorem exists_convex_stepPathDerivSecondMoment_lt : ∃ f : ℝ → ℝ,
    Differentiable ℝ f ∧ (∀ x, |deriv f x| ≤ 5) ∧ Differentiable ℝ (deriv f) ∧
      (∀ x, |deriv (deriv f) x| ≤ 9) ∧ ConvexOn ℝ univ f ∧
        IsStepPath 1 (fun p => p) κ[0] ∧ IsStepPath 1 (fun p => p) κ[1] ∧
          stepPathDerivSecondMoment f 1 1 (fun p => p) κ[0] 0 <
            stepPathDerivSecondMoment f 1 1 (fun p => p) κ[1] 0 := by
  obtain ⟨s, hs⟩ : ∃ s, s = 6 + Real.log 5 / 2 := ⟨_, rfl⟩
  have h6 : 6 ≤ s := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)]
  have h1 : Differentiable ℝ g[s] := fun x => (hasDerivAt_log_cosh_sub s x).1.differentiableAt
  have h2 : Differentiable ℝ (deriv g[s]) := by
    rw [deriv_log_cosh_sub]
    exact fun x => (hasDerivAt_log_cosh_sub s x).2.differentiableAt
  have h3 (x : ℝ) : deriv (deriv g[s]) x = 9 * (1 - Real.tanh (3 * x + s) ^ 2) := by
    rw [deriv_log_cosh_sub, (hasDerivAt_log_cosh_sub s x).2.deriv]
  have h4 (x : ℝ) : 0 ≤ 1 - Real.tanh (3 * x + s) ^ 2 :=
    sub_nonneg.2 (sq_le_one_iff_abs_le_one _ |>.2 (Real.abs_tanh_lt_one _).le)
  refine ⟨g[s], h1, abs_deriv_log_cosh_sub_le s, h2, fun x => ?_, ?_, isStepPath_const le_rfl,
    isStepPath_const zero_le_one, ?_⟩
  · rw [h3, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
    linarith [Real.abs_one_sub_tanh_sq_le (3 * x + s)]
  · refine convexOn_univ_of_deriv2_nonneg h1 h2 fun x => ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h3]
    linarith [h4 x]
  · rw [stepPathDerivSecondMoment_log_cosh_sub_zero hs]
    exact stepPathDerivSecondMoment_log_cosh_sub_one_pos h6

end SpinGlasses
