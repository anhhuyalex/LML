/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.MillsRatio

/-!
# The Gaussian quantile at the level `1 - 1 / t`

Two-sided bounds for the quantile of the standard Gaussian law at the level `1 - 1 / t`, which is
about the size of the largest of `t` independent standard Gaussian variables. Both bounds are
`√(2 log t - log (log t) - c)`, with `c = log (4 π)` from below and `c = log π` from above.

## Main results

* `ProbabilityTheory.quantile_gaussianReal_one_sub_inv_le`: the upper bound, for `t > 1`.
* `ProbabilityTheory.sqrt_le_quantile_gaussianReal_one_sub_inv`: the lower bound, for `t ≥ 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 11.7.
-/

open MeasureTheory Set Real TauCeti.Probability

public section

namespace ProbabilityTheory

/-- The exponential of half a logarithm is a square root. -/
private theorem exp_half_log {y : ℝ} (hy : 0 < y) : exp (log y / 2) = √y := by
  rw [← log_sqrt hy.le, exp_log (sqrt_pos.2 hy)]

/-- The standard Gaussian density at `√(2 log t - log (log t) - c)`. -/
private theorem gaussianPDFReal_sqrt_eq {t c : ℝ} (ht : 1 < t)
    (h : 0 ≤ 2 * log t - log (log t) - c) :
    gaussianPDFReal 0 1 √(2 * log t - log (log t) - c) =
      √(log t) * exp (c / 2) / (√(2 * π) * t) := by
  have hl := log_pos ht
  rw [gaussianPDFReal]
  simp only [sub_zero, NNReal.coe_one, mul_one, sq_sqrt h]
  have h : exp (-(2 * log t - log (log t) - c) / 2) = √(log t) * exp (c / 2) / t := by
    have h1 : -(2 * log t - log (log t) - c) / 2 = log (log t) / 2 + c / 2 - log t := by ring
    rw [h1, exp_sub, exp_add, exp_half_log hl]
    rw [exp_log (by linarith)]
  rw [h]
  field_simp

/-- **The Gaussian quantile from above** (Boucheron, Lugosi and Massart, Exercise 11.7): for every
`t > 1`, the quantile at the level `1 - 1 / t` is at most `√(2 log t - log (log t) - log π)`. -/
theorem quantile_gaussianReal_one_sub_inv_le {t : ℝ} (ht : 1 < t) :
    (gaussianReal 0 1).quantile (1 - t⁻¹) ≤ √(2 * log t - log (log t) - log π) := by
  have hl := log_pos ht
  have ht0 : 0 < t := by linarith
  have hr : log t / 2 < 2 * log t - log (log t) - log π := by
    have h1 := log_le_sub_one_of_pos (show 0 < 3 / 2 * log t by positivity)
    rw [log_mul (by norm_num) hl.ne'] at h1
    have h2 : log π < log (3 / 2) + 1 := by
      rw [← log_exp 1, ← log_mul (by norm_num) (exp_pos 1).ne']
      exact log_lt_log pi_pos (by linarith [pi_lt_d2, exp_one_gt_d9])
    linarith
  set x := √(2 * log t - log (log t) - log π) with hx
  have hx0 : √(log t / 2) < x := sqrt_lt_sqrt (by positivity) hr
  have hs : 0 < √(log t / 2) := sqrt_pos.2 (by positivity)
  have hpdf : gaussianPDFReal 0 1 x = √(log t / 2) * t⁻¹ := by
    rw [hx, gaussianPDFReal_sqrt_eq ht (by linarith), exp_half_log pi_pos]
    rw [sqrt_mul zero_le_two, sqrt_div hl.le]
    field_simp
  rw [Measure.quantile_le_iff _ (sub_pos.2 (inv_lt_one_of_one_lt₀ ht))
    (sub_lt_self _ (inv_pos.2 ht0)), sub_le_comm, ← millsRatio_mul_gaussianPDFReal]
  rw [hpdf, ← mul_assoc]
  refine mul_le_of_le_one_left (inv_nonneg.2 ht0.le) ?_
  have h2 := mul_millsRatio_lt_one x
  nlinarith [millsRatio_pos x]

/-- **The Gaussian quantile from below** (Boucheron, Lugosi and Massart, Exercise 11.7): for
`t ≥ 2`, the quantile at the level `1 - 1 / t` is at least
`√(2 log t - log (log t) - log (4 π))`. The square root is `0` if its argument is negative. -/
theorem sqrt_le_quantile_gaussianReal_one_sub_inv {t : ℝ} (ht : 2 ≤ t) :
    √(2 * log t - log (log t) - log (4 * π)) ≤ (gaussianReal 0 1).quantile (1 - t⁻¹) := by
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht1
  have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
  have h0 : 0 ≤ (gaussianReal 0 1).quantile (1 - t⁻¹) := by
    refine le_of_not_gt fun h ↦ ?_
    have h1 := (Measure.quantile_le_iff (gaussianReal 0 1) (sub_pos.2 hti)
      (sub_lt_self _ (inv_pos.2 ht0))).1 le_rfl
    have h2 := strictMono_cdf_gaussianReal 0 one_ne_zero h
    rw [cdf_gaussianReal_self 0 one_ne_zero] at h2
    have h3 := inv_anti₀ two_pos ht
    linarith
  rcases le_or_gt (2 * log t - log (log t) - log (4 * π)) 0 with hr | hr
  · rwa [sqrt_eq_zero'.2 hr]
  set x := √(2 * log t - log (log t) - log (4 * π)) with hx
  have hx0 : 0 < x := sqrt_pos.2 hr
  have hx2 : x ^ 2 = 2 * log t - log (log t) - log (4 * π) := sq_sqrt hr.le
  have hc : 2 ≤ log (log t) + log (4 * π) := by
    rw [← log_mul hl.ne' (by positivity), le_log_iff_exp_le (by positivity)]
    have h1 : log 2 ≤ log t := log_le_log two_pos ht
    have h2 : rexp 2 = rexp 1 * rexp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_d9, exp_pos 1, log_two_gt_d9, pi_gt_d2]
  refine ((Measure.lt_quantile_one_sub_iff _ (inv_pos.2 ht0) hti).2 ?_).le
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, ← millsRatio_mul_gaussianPDFReal]
  have hpdf : gaussianPDFReal 0 1 x = √(2 * log t) * t⁻¹ := by
    have h4 : √(4 * π) = 2 * √π := by
      rw [sqrt_mul (by norm_num), (sqrt_eq_iff_mul_self_eq (by norm_num) zero_le_two).2]
      norm_num
    rw [hx, gaussianPDFReal_sqrt_eq ht1 hr.le, exp_half_log (by positivity), h4]
    simp only [sqrt_mul zero_le_two]
    have : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    field_simp
    nlinarith
  rw [hpdf, ← mul_assoc]
  refine lt_mul_of_one_lt_left (inv_pos.2 ht0) ?_
  have hM := sqrt_sq_add_four_sub_div_two_lt_millsRatio x
  set r := √(x ^ 2 + 4)
  have hr2 : r ^ 2 = x ^ 2 + 4 := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hb : (r + x) / 2 ≤ √(2 * log t) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg (r - x)])
  have hxr : x < r := lt_of_pow_lt_pow_left₀ 2 hr0 (by linarith)
  calc (1 : ℝ) = (r - x) / 2 * ((r + x) / 2) := by linarith
    _ < millsRatio x * ((r + x) / 2) := mul_lt_mul_of_pos_right hM (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (millsRatio_pos x).le

end ProbabilityTheory
