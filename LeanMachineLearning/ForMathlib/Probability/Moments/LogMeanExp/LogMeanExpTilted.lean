/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic

/-!
# The difference of two log-mean-exponentials

The difference `Λ_t(X) - Λ_t(Y)` of two log-mean-exponentials `Λ_t(X) = t⁻¹ log 𝔼 exp (t X)` is the
log-mean-exponential of `X - Y` for the measure tilted by `t Y`. So a bound of `X - Y` that holds
for all probability measures gives a bound of the difference.

## Main results

* `ProbabilityTheory.logMeanExp_sub_logMeanExp_eq_tilted`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
  {t : ℝ}

/-- **The difference of two log-mean-exponentials** is a log-mean-exponential for the tilted
measure. -/
theorem logMeanExp_sub_logMeanExp_eq_tilted (hX : t = 0 → Integrable X μ)
    (hY : t = 0 → Integrable Y μ) (hYe : Integrable (fun ω => Real.exp (t * Y ω)) μ)
    (hXe : Integrable (fun ω => Real.exp (t * X ω)) μ) :
    logMeanExp X μ t - logMeanExp Y μ t =
      logMeanExp (fun ω => X ω - Y ω) (μ.tilted fun ω => t * Y ω) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [logMeanExp_zero, zero_mul]
    rw [tilted_const, integral_sub (hX rfl) (hY rfl)]
  · rw [logMeanExp_of_ne_zero ht, logMeanExp_of_ne_zero ht, logMeanExp_of_ne_zero ht,
      integral_exp_tilted, Real.log_div (integral_exp_pos ?_).ne' (integral_exp_pos hYe).ne']
    · simp only [Pi.add_apply, add_sub_cancel, mul_sub]
    · simpa only [Pi.add_apply, ← mul_add, add_sub_cancel] using hXe

end ProbabilityTheory
