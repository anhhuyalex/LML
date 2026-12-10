/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive numbers whose normalized logarithms are close

* `Real.le_exp_mul_of_abs_inv_mul_log_sub_le`: if `N⁻¹ log a` and `N⁻¹ log b` are both within `u`
  of a common center, then `a ≤ exp (2 N u) * b`.
-/

@[expose] public section

namespace Real

/-- `log` is `e^a`-Lipschitz on `[e^{-a}, ∞)`. -/
theorem abs_log_sub_log_le_of_exp_neg_le {a s t : ℝ}
    (hs : Real.exp (-a) ≤ s) (ht : Real.exp (-a) ≤ t) :
    |Real.log s - Real.log t| ≤ Real.exp a * |s - t| := by
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs
  have ht0 : 0 < t := (Real.exp_pos _).trans_le ht
  have hinv : ∀ r, Real.exp (-a) ≤ r → r⁻¹ ≤ Real.exp a := fun r hr => by
    rw [inv_le_comm₀ ((Real.exp_pos _).trans_le hr) (Real.exp_pos _), ← Real.exp_neg]
    exact hr
  have h1 : Real.log s - Real.log t ≤ Real.exp a * |s - t| := by
    rw [← Real.log_div hs0.ne' ht0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
    calc _ ≤ s / t - 1 := this
      _ = (s - t) * t⁻¹ := by field_simp
      _ ≤ |s - t| * Real.exp a :=
        mul_le_mul (le_abs_self _) (hinv t ht) (inv_nonneg.2 ht0.le) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h2 : Real.log t - Real.log s ≤ Real.exp a * |s - t| := by
    rw [← Real.log_div ht0.ne' hs0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
    calc _ ≤ t / s - 1 := this
      _ = (t - s) * s⁻¹ := by field_simp
      _ ≤ |s - t| * Real.exp a :=
        mul_le_mul (by rw [abs_sub_comm]; exact le_abs_self _) (hinv s hs)
          (inv_nonneg.2 hs0.le) (abs_nonneg _)
      _ = _ := mul_comm _ _
  rw [abs_le]
  constructor <;> linarith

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
