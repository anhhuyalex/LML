/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.IidLogSumExp
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The expected maximum of independent Gaussian variables is asymptotic to `√(2 log N)`

The convergence in probability is `ProbabilityTheory.tendstoInMeasure_sup'_div_sqrt_two_mul_log`.
This file has the convergence of the means. The random energy model gives it: for `t ≥ 1` the mean
of `log ∑ᵢ exp (t √(2 log N) gᵢ)`, divided by `2 t log N`, tends to `1`, and it differs from the
mean of the maximum divided by `√(2 log N)` by at most `1 / (2 t)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.17.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

variable {α : Type*} {l : Filter α} {κ : α → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]

/-- **The expected maximum of independent Gaussian variables**: the mean of the maximum of `N`
independent standard Gaussian variables, divided by `√(2 log N)`, tends to `1` for `N → ∞`. -/
theorem tendsto_integral_max_gaussian_div_sqrt
    (hκ : Tendsto (fun n ↦ Fintype.card (κ n)) l atTop) :
    Tendsto (fun n ↦ (∫ g : κ n → ℝ, g.max ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
      √(2 * log (Fintype.card (κ n)))) l (𝓝 1) := by
  have hL : ∀ᶠ n in l, 0 < log (Fintype.card (κ n)) :=
    (hκ.eventually_gt_atTop 1).mono fun n hn ↦ log_pos (by exact_mod_cast hn)
  have hint (n : α) (i : κ n) :
      Integrable (fun g : κ n → ℝ ↦ g i) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : κ n ↦ gaussianReal 0 1) (f := id)
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
  have key {t : ℝ} (ht : 1 ≤ t) := (tendsto_integral_log_sum_exp_gaussian_div_log_card hκ
    (zero_le_one.trans ht)).div_const (2 * t)
  have hlim {t : ℝ} (ht : 1 ≤ t) : (if t ≤ 1 then 1 + t ^ 2 else 2 * t) / (2 * t) = 1 := by
    split_ifs with h
    · rw [le_antisymm h ht]
      norm_num
    · exact div_self (by positivity)
  have hs {n : α} (hn : 0 < log (Fintype.card (κ n))) {t : ℝ} (ht : 0 < t) (I : ℝ) :
      (t * √(2 * log (Fintype.card (κ n))))⁻¹ * I / √(2 * log (Fintype.card (κ n))) =
        I / log (Fintype.card (κ n)) / (2 * t) := by
    have h := sq_sqrt (mul_pos two_pos hn).le
    have h0 := sqrt_pos.2 (mul_pos two_pos hn)
    rw [div_div, div_eq_div_iff h0.ne' (by positivity)]
    have h1 := hn.ne'
    field_simp
    linear_combination -I * h
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · set t := max 1 (1 - c)⁻¹ with ht
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht0 : 0 < t := one_pos.trans_le ht1
    have hct : c < 1 - 1 / (2 * t) := by
      have h1 : t⁻¹ ≤ 1 - c := inv_le_of_inv_le₀ (sub_pos.2 hc) (le_max_right _ _)
      have h2 : 1 / (2 * t) < t⁻¹ := by
        rw [one_div]
        exact inv_strictAnti₀ ht0 (by linarith)
      linarith
    have h1 := (key ht1).sub_const (1 / (2 * t))
    rw [hlim ht1] at h1
    filter_upwards [h1.eventually_const_lt hct, hL] with n hn hLn
    have h0 := sqrt_pos.2 (mul_pos two_pos hLn)
    have h2 := inv_mul_integral_log_sum_exp_le (mul_pos ht0 h0) (hint n)
    refine hn.trans_le ?_
    rw [← hs hLn ht0, ← div_self hLn.ne', ← hs hLn ht0, ← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 h2) h0.le
  · have h1 := key le_rfl
    rw [hlim le_rfl] at h1
    filter_upwards [h1.eventually_lt_const hc, hL] with n hn hLn
    have h0 := sqrt_pos.2 (mul_pos two_pos hLn)
    refine lt_of_le_of_lt ?_ hn
    rw [← hs hLn one_pos]
    exact div_le_div_of_nonneg_right
      (integral_max_le_inv_mul_integral_log_sum_exp (mul_pos one_pos h0) (hint n)) h0.le

end ProbabilityTheory
