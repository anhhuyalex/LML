/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.QuadraticExponentialMoment
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Gaussian tails give sub-Gaussian variables

If `ℙ(t ≤ |X|) ≤ C exp (-b t²)` for all `t > 0`, then `X - 𝔼 X` is sub-Gaussian, with a variance
proxy of order `log (1 + C) / b`. The mean of `X` may be any number. This is the way to use chaining
for a process whose increments are not centered, but have Gaussian tails.

## Main results

* `ProbabilityTheory.integrable_sq_and_integral_sq_le_of_measureReal_abs_ge_le`: the second moment.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_measureReal_abs_ge_le`: the variance proxy.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018),
  Proposition 2.5.2 and Lemma 2.6.8.
-/

public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {b C : ℝ}

/-- A random variable with a Gaussian tail is square integrable, and its second moment is at most
`(2 / b) log (1 + C)`. -/
theorem integrable_sq_and_integral_sq_le_of_measureReal_abs_ge_le (hX : AEMeasurable X μ)
    (hb : 0 < b) (h : ∀ t, 0 < t → μ.real {ω | t ≤ |X ω|} ≤ C * exp (-(b * t ^ 2))) :
    Integrable (fun ω ↦ X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ 2 / b * log (1 + C) := by
  obtain ⟨hi, hle⟩ := integral_exp_mul_sq_le_of_measureReal_abs_ge_le hX (half_pos hb).le
    (half_lt_self hb) h
  have hsq : Integrable (fun ω ↦ b / 2 * X ω ^ 2) μ :=
    hi.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [norm_of_nonneg (by positivity)]
      linarith [add_one_le_exp (b / 2 * X ω ^ 2)])
  have hsq' : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (half_pos hb).ne', one_mul] using
      hsq.const_mul (b / 2)⁻¹
  refine ⟨hsq', ?_⟩
  have hj : exp (∫ ω, b / 2 * X ω ^ 2 ∂μ) ≤ ∫ ω, exp (b / 2 * X ω ^ 2) ∂μ :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hsq hi
  have hA : ∫ ω, exp (b / 2 * X ω ^ 2) ∂μ ≤ 1 + C := by
    convert hle using 1
    rw [probReal_univ]
    field
  have h1 := log_le_log (exp_pos _) (hj.trans hA)
  rw [log_exp, integral_const_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

/-- **A random variable with a Gaussian tail is sub-Gaussian after centering.** If
`ℙ(t ≤ |X|) ≤ C exp (-b t²)` for all `t > 0`, then `X - 𝔼 X` is sub-Gaussian with variance proxy
`(2 + 16 log (1 + C)) / b`. The mean of `X` need not be `0`. -/
theorem hasSubgaussianMGF_sub_integral_of_measureReal_abs_ge_le (hX : AEMeasurable X μ)
    (hb : 0 < b) (h : ∀ t, 0 < t → μ.real {ω | t ≤ |X ω|} ≤ C * exp (-(b * t ^ 2))) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) ((2 + 16 * log (1 + C)) / b).toNNReal μ := by
  obtain ⟨hi, hle⟩ := integral_exp_mul_sq_le_of_measureReal_abs_ge_le hX (half_pos hb).le
    (half_lt_self hb) h
  obtain ⟨hsq, hsqle⟩ := integrable_sq_and_integral_sq_le_of_measureReal_abs_ge_le hX hb h
  have hA : ∫ ω, exp (b / 2 * X ω ^ 2) ∂μ ≤ 1 + C := by
    convert hle using 1
    rw [probReal_univ]
    field
  have hA0 : 0 < 1 + C := (integral_exp_pos hi).trans_le hA
  have hL2 : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 hsq
  set m := ∫ ω, X ω ∂μ
  have hm : b / 2 * m ^ 2 ≤ log (1 + C) := by
    have h1 : m ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
      have := variance_nonneg X μ
      rw [variance_eq_sub hL2] at this
      simpa only [Pi.pow_apply, sub_nonneg] using this
    have h2 := h1.trans hsqle
    rw [div_mul_eq_mul_div, le_div_iff₀ hb] at h2
    linarith
  have hpt (ω : Ω) : exp ((X ω - m) ^ 2 / (4 / b)) ≤ (1 + C) * exp (b / 2 * X ω ^ 2) := by
    rw [← exp_log hA0, ← exp_add, exp_le_exp]
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith [mul_nonneg hb.le (sq_nonneg (X ω + m))]
  have hi' : Integrable (fun ω ↦ exp ((X ω - m) ^ 2 / (4 / b))) μ :=
    (hi.const_mul (1 + C)).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      simpa only [norm_of_nonneg (exp_pos _).le] using hpt ω)
  have key := hasSubgaussianMGF_of_integral_exp_sq_div_le (X := fun ω ↦ X ω - m) (K := 4 / b)
    (A := (1 + C) ^ 2) (hX.sub_const m).aestronglyMeasurable
    (by rw [integral_sub (hL2.integrable one_le_two) (integrable_const _)]; simp [m])
    (by positivity) hi' ?_
  · convert key using 2
    rw [log_pow]
    push_cast
    ring
  · calc _ ≤ ∫ ω, (1 + C) * exp (b / 2 * X ω ^ 2) ∂μ :=
        integral_mono hi' (hi.const_mul _) hpt
      _ ≤ _ := by
        rw [integral_const_mul, sq]
        exact mul_le_mul_of_nonneg_left hA hA0.le

end ProbabilityTheory
