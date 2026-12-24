/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Positive numbers whose normalized logarithms are close

* `Real.mul_abs_log_sub_log_le`: `m * |log a - log b| ≤ |a - b|` for `m ≤ a`, `m ≤ b` (the
  Lipschitz bound of `log` on `[m, ∞)`; statement adapted from TauCeti).
* `Real.abs_log_le_of_exp_neg_le_of_le_exp`: `|log x| ≤ S` for `e^{-S} ≤ x ≤ e^S`.
* `Real.abs_log_sub_log_le_exp_mul`: `log` is `e^S`-Lipschitz on `[e^{-S}, ∞)`.
* `Real.le_exp_mul_of_abs_inv_mul_log_sub_le`: if `N⁻¹ log a` and `N⁻¹ log b` are both within `u`
  of a common center, then `a ≤ exp (2 N u) * b`.
-/

@[expose] public section

namespace Real

/-- **The logarithm of a number in `[e^{-S}, e^S]`** is at most `S` in absolute value. -/
theorem abs_log_le_of_exp_neg_le_of_le_exp {x S : ℝ} (h1 : exp (-S) ≤ x) (h2 : x ≤ exp S) :
    |log x| ≤ S :=
  have hx := (exp_pos _).trans_le h1
  abs_le.2 ⟨(le_log_iff_exp_le hx).2 h1, (log_le_iff_le_exp hx).2 h2⟩

/-- **The logarithm is `e^S`-Lipschitz on `[e^{-S}, ∞)`.** -/
theorem abs_log_sub_log_le_exp_mul {a b S : ℝ} (ha : exp (-S) ≤ a) (hb : exp (-S) ≤ b) :
    |log a - log b| ≤ exp S * |a - b| := by
  have h := mul_abs_log_sub_log_le ha hb
  rwa [exp_neg, inv_mul_le_iff₀ (exp_pos S)] at h

/-- **Two numbers with a common center for `N⁻¹ log`.** If `N > 0`, `b > 0` and both
`N⁻¹ log a` and `N⁻¹ log b` are within `u` of a number `c`, then `a ≤ exp (2 N u) * b`. No sign
condition on `a` is needed: for `a ≤ 0` the conclusion is trivial. -/
theorem le_exp_mul_of_abs_inv_mul_log_sub_le {N a b c u : ℝ} (hN : 0 < N)
    (hb : 0 < b) (hau : |N⁻¹ * Real.log a - c| ≤ u) (hbu : |N⁻¹ * Real.log b - c| ≤ u) :
    a ≤ Real.exp (2 * N * u) * b := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (by positivity)
  have h1 : Real.log a ≤ N * (c + u) := by
    have := (abs_le.1 hau).2
    rw [← inv_mul_le_iff₀ hN]; linarith
  have h2 : N * (c - u) ≤ Real.log b := by
    have := (abs_le.1 hbu).1
    rw [← le_inv_mul_iff₀ hN]; linarith
  calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
    _ ≤ Real.exp (2 * N * u + Real.log b) := Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hb]

end Real
