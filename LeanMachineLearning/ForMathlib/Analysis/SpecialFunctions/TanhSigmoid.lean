/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two weighted states and the hyperbolic tangent

If a state `s = ±1` has weight `e^{a + s x}`, the probability of `s = +1` is `(1 + tanh x) / 2`,
which is `sigmoid (2 x)`. This is the heat-bath probability of the Glauber dynamics
(Krzakala--Zdeborová, Exercise 1.5, Part I (a)).
-/

@[expose] public section

namespace Real

/-- `(1 + tanh x) / 2 = e^x / (e^x + e^{-x})`. -/
theorem one_add_tanh_div_two (x : ℝ) :
    (1 + Real.tanh x) / 2 = Real.exp x / (Real.exp x + Real.exp (-x)) := by
  have h : 0 < Real.exp x + Real.exp (-x) := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp
  ring

/-- **Two-state heat bath:** a state with weight `e^{a + x}` against one with weight `e^{a - x}`
has probability `(1 + tanh x) / 2`, for every real `a` and `x`. -/
theorem exp_add_div_exp_add_add_exp_sub (a x : ℝ) :
    Real.exp (a + x) / (Real.exp (a + x) + Real.exp (a - x)) = (1 + Real.tanh x) / 2 := by
  rw [one_add_tanh_div_two, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← mul_add,
    mul_div_mul_left _ _ (Real.exp_pos a).ne']

/-- `(1 + tanh x) / 2 = sigmoid (2 x)`. -/
theorem one_add_tanh_div_two_eq_sigmoid (x : ℝ) :
    (1 + Real.tanh x) / 2 = Real.sigmoid (2 * x) := by
  have h1 : 0 < Real.exp x + Real.exp (-x) := by positivity
  have h2 : 0 < 1 + Real.exp (-(2 * x)) := by positivity
  have h3 : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [one_add_tanh_div_two, Real.sigmoid_def, inv_eq_one_div, div_eq_div_iff h1.ne' h2.ne']
  linear_combination h3

/-- `tanh x = 2 sigmoid (2 x) - 1`. -/
theorem tanh_eq_two_mul_sigmoid_two_mul_sub_one (x : ℝ) :
    Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  linarith [one_add_tanh_div_two_eq_sigmoid x]

/-- `tanh` tends to `1` at `+∞`. -/
theorem tendsto_tanh_atTop : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have h := ((Real.tendsto_sigmoid_atTop.comp
    (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 2).sub_const 1
  have e : Real.tanh = fun x => 2 * Real.sigmoid (2 * x) - 1 :=
    funext tanh_eq_two_mul_sigmoid_two_mul_sub_one
  rw [e]
  norm_num at h
  simpa [Function.comp_def] using h

/-- `tanh` tends to `-1` at `-∞`. -/
theorem tendsto_tanh_atBot : Filter.Tendsto Real.tanh Filter.atBot (nhds (-1)) := by
  have h := ((Real.tendsto_sigmoid_atBot.comp
    (Filter.tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))).const_mul 2).sub_const 1
  have e : Real.tanh = fun x => 2 * Real.sigmoid (2 * x) - 1 :=
    funext tanh_eq_two_mul_sigmoid_two_mul_sub_one
  rw [e]
  norm_num at h
  simpa [Function.comp_def] using h

/-- `x tanh (β x) → |x|` as `β → +∞`: the zero-temperature limit of `x tanh (β x)`. -/
theorem tendsto_mul_tanh_mul_atTop (x : ℝ) :
    Filter.Tendsto (fun β : ℝ => x * Real.tanh (β * x)) Filter.atTop (nhds |x|) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := (tendsto_tanh_atBot.comp (Filter.tendsto_id.atTop_mul_const_of_neg hx)).const_mul x
    rw [abs_of_neg hx]
    simpa [Function.comp_def] using h
  · simp
  · have h := (tendsto_tanh_atTop.comp (Filter.tendsto_id.atTop_mul_const hx)).const_mul x
    rw [abs_of_pos hx]
    simpa [Function.comp_def] using h

end Real
