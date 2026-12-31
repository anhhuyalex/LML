/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TwentyFivePowExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `2 e λ / a ^ 2 ≤ exp λ` for `λ = 4 (1 + log (1 / a))`

* `Real.two_mul_exp_one_mul_div_sq_le_exp`: for `0 < a ≤ 1` and `l = 4 (1 + log (1 / a))`,
  `2 * exp 1 * l / a ^ 2 ≤ exp l`.
-/

@[expose] public section

namespace Real

/-- For `0 < a ≤ 1` and `l = 4 (1 + log (1 / a))`, `2 e l / a ^ 2 ≤ exp l`. -/
theorem two_mul_exp_one_mul_div_sq_le_exp {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    2 * Real.exp 1 * (4 * (1 + Real.log (1 / a))) / a ^ 2 ≤
      Real.exp (4 * (1 + Real.log (1 / a))) := by
  have hexpu : Real.exp (Real.log (1 / a)) = 1 / a := Real.exp_log (by positivity)
  have h1u : 1 + Real.log (1 / a) ≤ 1 / a := by
    have := Real.add_one_le_exp (Real.log (1 / a))
    rw [hexpu] at this; linarith
  have hexplam : Real.exp (4 * (1 + Real.log (1 / a))) = Real.exp 4 / a ^ 4 := by
    have h := Real.exp_natCast_mul 4 (Real.log (1 / a))
    rw [hexpu, Nat.cast_ofNat] at h
    rw [mul_one_add, Real.exp_add, h]
    field_simp
  rw [hexplam, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 8 * Real.exp 1 ≤ Real.exp 4 := by
    have := Real.exp_one_lt_d9
    have := Real.twentyFive_le_exp_four
    linarith
  have h5 : (1 + Real.log (1 / a)) * a ^ 2 ≤ a := by
    have := mul_le_mul_of_nonneg_right h1u (sq_nonneg a)
    have h6 : 1 / a * a ^ 2 = a := by field_simp
    linarith
  have h7 : 2 * Real.exp 1 * (4 * (1 + Real.log (1 / a))) * a ^ 2 ≤ Real.exp 4 := by
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 8 * Real.exp 1)
    nlinarith [Real.exp_pos 1]
  have := mul_le_mul_of_nonneg_right h7 (sq_nonneg a)
  nlinarith

end Real
