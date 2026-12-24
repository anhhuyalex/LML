/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A bound of the derivative by the function and the second derivative

If `|h| ≤ a` and `|h''| ≤ M` on the real line, then `|h'| ≤ 2 a / s + M s` for every `s > 0`. The
best choice of `s` gives a bound of the order `√(a M)`, which is the inequality of Landau up to the
constant. So a sequence of functions with bounded second derivatives that converges uniformly has
uniformly convergent derivatives.

## Main results

* `abs_deriv_le_div_add_mul`.
-/

@[expose] public section

/-- **A bound of the derivative by the function and the second derivative.** -/
theorem abs_deriv_le_div_add_mul {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hh' : Differentiable ℝ (deriv h)) {a M : ℝ} (ha : ∀ x, |h x| ≤ a)
    (hM : ∀ x, |deriv (deriv h) x| ≤ M) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |deriv h x| ≤ 2 * a / s + M * s := by
  obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_slope h (lt_add_of_pos_right x hs)
    hh.continuous.continuousOn hh.differentiableOn
  rw [add_sub_cancel_left] at hy'
  have h1 : |deriv h y| ≤ 2 * a / s := by
    rw [hy', abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [ha x, ha (x + s)])) hs.le
  have h2 := (hh'.lipschitzWith_of_abs_deriv_le hM).dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_of_pos (sub_pos.2 hy.1),
    Real.coe_toNNReal _ ((abs_nonneg _).trans (hM 0))] at h2
  have h3 := mul_le_mul_of_nonneg_left (show y - x ≤ s by linarith [hy.2])
    ((abs_nonneg _).trans (hM 0))
  linarith [abs_sub_abs_le_abs_sub (deriv h x) (deriv h y)]
