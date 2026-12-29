/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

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
