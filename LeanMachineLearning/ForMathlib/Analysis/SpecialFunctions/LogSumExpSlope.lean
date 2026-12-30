/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Increments of a log-partition function between two inverse temperatures

For a function `H` on a finite set, the increment of `a ↦ log ∑ x, exp (a H x)` between `a` and `b`
lies between `(b - a)` times the Gibbs averages of `H` at `a` and at `b`. This is the convexity of
the log-partition function, with its derivative written as a Gibbs average.

If `H ≥ -R`, the increment is at least `-(b - a) R`, and it is at most `(b - a) / a` times the
log-partition function at `a`
(`Finset.log_sum_exp_mul_sub_mem_Icc`).
-/

public section

open Real

/-- **Slope bounds for a log-partition function.** With `⟨H⟩_a` the Gibbs average of `H` for the
weights `exp (a H x)`, the increment of `log ∑ exp (a H)` from `a` to `b` is between `(b - a) ⟨H⟩_a`
and `(b - a) ⟨H⟩_b`. The numbers `a` and `b` can be in any order. -/
theorem log_sum_exp_mul_sub_bounds {S : Type*} [Fintype S] [Nonempty S] (H : S → ℝ) (a b : ℝ) :
    (b - a) * ((∑ x, exp (a * H x) * H x) / ∑ x, exp (a * H x)) ≤
        log (∑ x, exp (b * H x)) - log (∑ x, exp (a * H x)) ∧
      log (∑ x, exp (b * H x)) - log (∑ x, exp (a * H x)) ≤
        (b - a) * ((∑ x, exp (b * H x) * H x) / ∑ x, exp (b * H x)) := by
  have key (s t : ℝ) : (t - s) * ((∑ x, exp (s * H x) * H x) / ∑ x, exp (s * H x)) ≤
      log (∑ x, exp (t * H x)) - log (∑ x, exp (s * H x)) := by
    have h := log_sum_exp_add_tangent_le (fun _ => 0) (fun x => s * H x) (fun x => t * H x)
    simp only [zero_add] at h
    have e : (t - s) * ((∑ x, exp (s * H x) * H x) / ∑ x, exp (s * H x)) =
        ∑ x, (exp (s * H x) / ∑ y, exp (s * H y)) * (t * H x - s * H x) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  exact ⟨key a b, by linarith [key b a]⟩

/-- **Increments for a function with a lower bound.** Let `H ≥ -R` on the nonempty finite set `S`,
and let `L a = log ∑ x ∈ S, exp (a H x)`. For `0 < a ≤ b` we have `-(b - a) R ≤ L b - L a ≤ ((b - a)
/ a) L a`. So a bound for `L a` controls the increment, without an upper bound for `H`. The second
inequality does not use the lower bound of `H`. -/
theorem Finset.log_sum_exp_mul_sub_mem_Icc {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {H : ι → ℝ} {R : ℝ} (hH : ∀ x ∈ S, -R ≤ H x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (∑ x ∈ S, exp (b * H x)) - log (∑ x ∈ S, exp (a * H x)) ∈
      Set.Icc (-((b - a) * R)) ((b - a) / a * log (∑ x ∈ S, exp (a * H x))) := by
  have hb : 0 < b := ha.trans_le hab
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add]
    nth_rw 1 [← log_exp ((b - a) * R)]
    rw [← log_div (Finset.sum_pos (fun _ _ => exp_pos _) hS).ne' (exp_pos _).ne', Finset.sum_div]
    refine log_le_log (Finset.sum_pos (fun _ _ => by positivity) hS)
      (Finset.sum_le_sum fun x hx => ?_)
    rw [← exp_sub]
    exact exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hH x hx) (sub_nonneg.2 hab)])
  · have h := S.log_sum_exp_le_inv_mul_log_sum_exp_mul (fun x => b * H x) (t := a / b)
      (by positivity) ((div_le_one hb).2 hab)
    have e (x : ι) : a / b * (b * H x) = a * H x := by field_simp
    simp only [e, inv_div] at h
    rw [sub_div, div_self ha.ne', sub_mul, one_mul]
    exact sub_le_sub_right h _
