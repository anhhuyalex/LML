/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.SubGamma

/-!
# Expected log-sum-exp of sub-Gaussian families

These bounds apply to finite families of dependent real random variables over any probability
space, with a uniform bound on one exponential moment, or on their sub-Gaussian or sub-gamma
parameters.

## Main results

* `ProbabilityTheory.integral_log_sum_exp_le_of_mgf_le` uses one exponential moment.
* `ProbabilityTheory.integral_log_sum_exp_le_of_hasSubgaussianMGF` bounds the log-sum-exp of
  sub-Gaussian variables.
* `ProbabilityTheory.integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral` allows
  sub-Gaussian fluctuations around unequal means.
* `ProbabilityTheory.integral_log_sum_exp_le_of_hasSubgammaMGF_sub_integral` needs only an upper
  tail bound.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal

namespace ProbabilityTheory

/-- **The expected log-sum-exp from one exponential moment.** Let `Y k`, for `k` in a finite set
`κ`, be integrable random variables, and let `t ∈ (0, 1]` with `𝔼 exp (t Y k) ≤ exp c` for every
`k`. Then `𝔼 log ∑ₖ exp (Y k) ≤ (log |κ| + c) / t`. The variables may be dependent. Since
`(∑ₖ xₖ) ^ t ≤ ∑ₖ xₖ ^ t`, this is Jensen's inequality for `∑ₖ exp (t Y k)`. -/
theorem integral_log_sum_exp_le_of_mgf_le {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : κ → Ω → ℝ} {t c : ℝ}
    (hY : ∀ k, Integrable (Y k) P) (hexp : ∀ k, Integrable (fun ω => Real.exp (t * Y k ω)) P)
    (hc : ∀ k, mgf (Y k) P t ≤ Real.exp c) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P ≤ (Real.log (Fintype.card κ) + c) / t := by
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hmean : ∫ ω, ∑ k, Real.exp (t * Y k ω) ∂P ≤ Fintype.card κ * Real.exp c := by
    rw [integral_finsetSum _ fun k _ => hexp k]
    exact (Finset.sum_le_sum fun k _ => hc k).trans_eq (by simp)
  calc ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P
      ≤ t⁻¹ * ∫ ω, Real.log (∑ k, Real.exp (t * Y k ω)) ∂P :=
        integral_log_sum_exp_le_inv_mul hY ht0 ht1
    _ ≤ t⁻¹ * Real.log (Fintype.card κ * Real.exp c) := by
        gcongr
        exact integral_log_le_log_of_integral_le (ae_of_all _ fun ω => by positivity)
          (integrable_finsetSum _ fun k _ => hexp k)
          (integrable_log_sum_exp fun k => (hY k).const_mul t) hmean
    _ = (Real.log (Fintype.card κ) + c) / t := by
        rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp, inv_mul_eq_div]

/-- **The expected log-sum-exp of sub-Gaussian variables.**  If `Y k`, `k` in a finite set `κ`, are
sub-Gaussian with parameter `v`, then for every `t ∈ (0, 1]`,
`𝔼 log ∑ₖ exp (Y k) ≤ log |κ| / t + v t / 2`.  The variables may be dependent. -/
theorem integral_log_sum_exp_le_of_hasSubgaussianMGF {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : κ → Ω → ℝ} {v : ℝ≥0}
    (hY : ∀ k, HasSubgaussianMGF (Y k) v P) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P ≤ Real.log (Fintype.card κ) / t + v * t / 2 := by
  refine (integral_log_sum_exp_le_of_mgf_le (fun k => (hY k).integrable)
    (fun k => (hY k).integrable_exp_mul t) (fun k => (hY k).mgf_le t) ht0 ht1).trans_eq ?_
  field_simp

/-- **Upper bound for the expected log-sum-exp of a finite family with sub-gamma fluctuations.** Let
`Y k` be integrable random variables with means at most `B`, and let the variables `Y k - 𝔼 Y k` be
sub-gamma with the variance factor `v` and the scale `c`. This is a condition on the upper tails
only. Then for every `t ∈ (0, 1]` with `c t < 1` we have
`𝔼 log ∑ₖ exp (Y k) ≤ B + (log |κ| / t + v t / (2 (1 - c t)))`. The variables may be dependent. -/
theorem integral_log_sum_exp_le_of_hasSubgammaMGF_sub_integral
    {κ Ω : Type*} [Fintype κ] [Nonempty κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : κ → Ω → ℝ} {v c : ℝ≥0} {B : ℝ}
    (hYi : ∀ k, Integrable (Y k) P)
    (hY : ∀ k, TauCeti.HasSubgammaMGF (fun ω => Y k ω - ∫ z, Y k z ∂P) v c P)
    (hB : ∀ k, ∫ z, Y k z ∂P ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hct : c * t < 1) :
    ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P ≤
      B + (Real.log (Fintype.card κ) / t + v * t / (2 * (1 - c * t))) := by
  have e (k : κ) (ω : Ω) : Real.exp (t * Y k ω) =
      Real.exp (t * ∫ z, Y k z ∂P) * Real.exp (t * (Y k ω - ∫ z, Y k z ∂P)) := by
    rw [← Real.exp_add, ← mul_add, add_sub_cancel]
  have hexp (k : κ) : Integrable (fun ω => Real.exp (t * Y k ω)) P := by
    simp only [e]
    exact ((hY k).integrable_exp_mul ht0.le hct).const_mul _
  refine (integral_log_sum_exp_le_of_mgf_le (c := t * B + v * t ^ 2 / (2 * (1 - c * t))) hYi hexp
    (fun k => ?_) ht0 ht1).trans_eq ?_
  · rw [Real.exp_add]
    simp only [mgf, e, integral_const_mul]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB k) ht0.le))
      ((hY k).mgf_le ht0.le hct) mgf_nonneg (Real.exp_pos _).le
  · have : 1 - c * t ≠ 0 := (sub_pos.2 hct).ne'
    field_simp
    ring

/-- Upper bound for the expected log-sum-exp of a finite family with sub-Gaussian fluctuations
and means at most `B`. The variables may be dependent. -/
theorem integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral
    {κ Ω : Type*} [Fintype κ] [Nonempty κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : κ → Ω → ℝ} {v : ℝ≥0} {B : ℝ}
    (hY : ∀ k, HasSubgaussianMGF (fun ω => Y k ω - ∫ z, Y k z ∂P) v P)
    (hB : ∀ k, ∫ z, Y k z ∂P ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ ω, Real.log (∑ k, Real.exp (Y k ω)) ∂P ≤
      B + (Real.log (Fintype.card κ) / t + v * t / 2) := by
  have hYi (k : κ) : Integrable (Y k) P :=
    ((hY k).integrable.fun_add (integrable_const (∫ z, Y k z ∂P))).congr
      (ae_of_all _ fun ω => sub_add_cancel _ _)
  simpa using integral_log_sum_exp_le_of_hasSubgammaMGF_sub_integral (c := 0) hYi
    (fun k => (hY k).hasSubgammaMGF) hB ht0 ht1 (by simp)

end ProbabilityTheory
