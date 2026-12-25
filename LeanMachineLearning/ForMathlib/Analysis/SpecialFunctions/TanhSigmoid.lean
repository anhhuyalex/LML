/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two weighted states and the hyperbolic tangent

If a state `s = ±1` has weight `e^{a + s x}`, the probability of `s = +1` is `(1 + tanh x) / 2`,
which is `sigmoid (2 x)`. This is the heat-bath probability of the Glauber dynamics
(Krzakala--Zdeborová, Exercise 1.5, Part I (a)).
-/

@[expose] public section

namespace Real

/-- `(1 + tanh x) / 2 = e^x / (e^x + e^{-x})`. -/
theorem one_add_tanh_div_two_eq_exp_div (x : ℝ) :
    (1 + Real.tanh x) / 2 = Real.exp x / (Real.exp x + Real.exp (-x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp
  ring

/-- `cosh x (1 + tanh x) = e^x`. -/
theorem cosh_mul_one_add_tanh (x : ℝ) : cosh x * (1 + tanh x) = exp x := by
  have := (cosh_pos x).ne'
  rw [← cosh_add_sinh, tanh_eq_sinh_div_cosh]
  field_simp

/-- `cosh x (1 + tanh x) = e^x`, in logarithmic form. -/
theorem log_cosh_add_log_one_add_tanh (x : ℝ) : log (cosh x) + log (1 + tanh x) = x := by
  rw [← log_mul (cosh_pos x).ne' (by linarith [neg_one_lt_tanh x]), cosh_mul_one_add_tanh, log_exp]

/-- **Two-state heat bath:** a state with weight `e^{a + x}` against one with weight `e^{a - x}`
has probability `(1 + tanh x) / 2`, for every real `a` and `x`. -/
theorem exp_add_div_exp_add_add_exp_sub (a x : ℝ) :
    Real.exp (a + x) / (Real.exp (a + x) + Real.exp (a - x)) = (1 + Real.tanh x) / 2 := by
  rw [one_add_tanh_div_two_eq_exp_div, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← mul_add,
    mul_div_mul_left _ _ (Real.exp_pos a).ne']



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
