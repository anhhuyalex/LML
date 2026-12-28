/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The function `x ↦ log (2 cosh (x + h))`

The first derivative is `tanh (x + h)` and the second derivative is `1 - tanh² (x + h)`. This file
collects the bounds for these derivatives. The second derivative is positive, and it decays at most
like `1 / cosh (2 x)`, with a constant that depends on `h`.

## Main results

* `Real.log_two_mul_cosh_add_derivative_bounds`: both derivatives are bounded by `1`, and the
  function is convex.
* `Real.exp_neg_mul_inv_cosh_le_one_sub_tanh_sq`: the lower bound for the second derivative.
-/

public section

open Set

namespace Real

/-- The first derivative of `x ↦ log (2 cosh (x + h))`. -/
theorem deriv_log_two_mul_cosh_comp_add (h : ℝ) :
    (deriv fun x => log (2 * cosh (x + h))) = fun x => tanh (x + h) :=
  funext fun x => ((hasDerivAt_log_two_mul_cosh _).comp_add_const x h).deriv

/-- The second derivative of `x ↦ log (2 cosh (x + h))`. -/
theorem deriv_deriv_log_two_mul_cosh_comp_add (h : ℝ) :
    (deriv (deriv fun x => log (2 * cosh (x + h)))) = fun x => 1 - tanh (x + h) ^ 2 := by
  rw [deriv_log_two_mul_cosh_comp_add]
  exact funext fun x => ((hasDerivAt_tanh_one_sub_sq _).comp_add_const x h).deriv

/-- The function `x ↦ log (2 cosh (x + h))` is convex, and its first two derivatives are bounded
by `1`. -/
theorem log_two_mul_cosh_add_derivative_bounds (h : ℝ) :
    (Differentiable ℝ fun x => log (2 * cosh (x + h))) ∧
      (∀ x, |deriv (fun x => log (2 * cosh (x + h))) x| ≤ 1) ∧
      Differentiable ℝ (deriv fun x => log (2 * cosh (x + h))) ∧
      (∀ x, |deriv (deriv fun x => log (2 * cosh (x + h))) x| ≤ 1) ∧
      ConvexOn ℝ univ fun x => log (2 * cosh (x + h)) := by
  have hd (x : ℝ) := (hasDerivAt_log_two_mul_cosh (x + h)).comp_add_const x h
  rw [deriv_deriv_log_two_mul_cosh_comp_add, deriv_log_two_mul_cosh_comp_add]
  refine ⟨fun x => (hd x).differentiableAt, fun x => (abs_tanh_lt_one _).le, fun x =>
    ((hasDerivAt_tanh_one_sub_sq (x + h)).comp_add_const x h).differentiableAt, fun x => ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith [tanh_sq_lt_one (x + h)])]
    linarith [sq_nonneg (tanh (x + h))]
  · refine MonotoneOn.convexOn_of_deriv convex_univ
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    rw [deriv_log_two_mul_cosh_comp_add]
    exact (tanh_strictMono.monotone.comp fun a b hab => by simpa using hab).monotoneOn _

/-- **A lower bound for the second derivative** of `x ↦ log (2 cosh (x + h))`. -/
theorem exp_neg_mul_inv_cosh_le_one_sub_tanh_sq (h x : ℝ) :
    exp (-(2 * |h|)) * (cosh (2 * x))⁻¹ ≤ 1 - tanh (x + h) ^ 2 := by
  have h1 : cosh (2 * (x + h)) ≤ exp (2 * |h|) * cosh (2 * x) := by
    rw [mul_add, cosh_add, cosh_eq (2 * x), sinh_eq (2 * x)]
    have a1 := exp_le_exp.2 (show 2 * h ≤ 2 * |h| by linarith [le_abs_self h])
    have a2 := exp_le_exp.2 (show -(2 * h) ≤ 2 * |h| by linarith [neg_abs_le h])
    rw [cosh_eq (2 * h), sinh_eq (2 * h)]
    linarith [mul_le_mul_of_nonneg_left a1 (exp_pos (2 * x)).le,
      mul_le_mul_of_nonneg_left a2 (exp_pos (-(2 * x))).le]
  have h2 : cosh (x + h) ^ 2 ≤ cosh (2 * (x + h)) := by
    linarith [cosh_two_mul (x + h), sq_nonneg (sinh (x + h))]
  rw [one_sub_tanh_sq, exp_neg, ← mul_inv, one_div]
  exact inv_anti₀ (pow_pos (cosh_pos _) 2) (h2.trans h1)

end Real
