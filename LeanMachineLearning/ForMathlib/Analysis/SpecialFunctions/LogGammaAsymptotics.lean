/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MultinomialEntropy
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Stirling's formula at first order for the Gamma function

For a real number `x → ∞` we have `log Γ(x + 1) = x log x - x + o(x)`. The proof compares `Γ(x + 1)`
with the factorials of `⌊x⌋` and `⌊x⌋ + 1`, because `Γ` is increasing on `[2, ∞)`.

## Main results

* `Real.tendsto_log_Gamma_add_one_div_sub_log`.
-/

public section

open Filter
open scoped Nat Topology

namespace Real

/-- The logarithm of the factorial of `⌊x⌋`, divided by `x`. -/
private theorem tendsto_log_factorial_floor_div_sub_log :
    Tendsto (fun x : ℝ => log (⌊x⌋₊ ! : ℝ) / x - log x) atTop (𝓝 (-1)) := by
  have hq : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hr : Tendsto (fun x : ℝ => (1 - (⌊x⌋₊ : ℝ) / x) * log x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlog
    all_goals
      filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : 0 < x := one_pos.trans_le hx
      have h := log_nonneg hx
    · exact mul_nonneg (sub_nonneg.2 ((div_le_one hx0).2 (Nat.floor_le hx0.le))) h
    · rw [one_sub_div hx0.ne', div_mul_eq_mul_div]
      gcongr
      exact mul_le_of_le_one_left h (by linarith only [Nat.lt_floor_add_one x])
  have h := (hq.mul ((tendsto_log_factorial_sub_div.comp tendsto_nat_floor_atTop).add
    ((hq.log one_ne_zero).sub_const 1))).sub hr
  simp only [log_one, zero_sub, zero_add, one_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : 0 < x := one_pos.trans_le hx
  have hn : (⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.floor_pos.2 hx).ne'
  rw [Function.comp_apply, log_div hn hx0.ne']
  field_simp
  ring

/-- **Stirling's formula at first order for the Gamma function:**
`log Γ(x + 1) = x log x - x + o(x)` for real `x → ∞`. -/
theorem tendsto_log_Gamma_add_one_div_sub_log :
    Tendsto (fun x : ℝ => log (Gamma (x + 1)) / x - log x) atTop (𝓝 (-1)) := by
  have hlog : Tendsto (fun x : ℝ => (log 2 + log x) / x) atTop (𝓝 0) := by
    simpa only [add_div, add_zero, id_eq] using (tendsto_const_nhds.div_atTop tendsto_id).add
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := tendsto_log_factorial_floor_div_sub_log
  have hup := h.add hlog
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hup ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := one_pos.trans_le hx
    have hn : (1 : ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.2 (Nat.floor_pos.2 hx)
    have h2 : x + 1 ∈ Set.Ici (2 : ℝ) := by
      rw [Set.mem_Ici]
      linarith only [hx]
  · gcongr
    rw [← Gamma_nat_eq_factorial]
    exact Gamma_strictMonoOn_Ici.monotoneOn (by rw [Set.mem_Ici]; linarith only [hn]) h2
      (by linarith only [Nat.floor_le hx0.le])
  · have h3 : Gamma (x + 1) ≤ (2 * x) * (⌊x⌋₊ ! : ℝ) := by
      refine (Gamma_strictMonoOn_Ici.monotoneOn h2 (b := ((⌊x⌋₊ + 1 : ℕ) : ℝ) + 1) ?_ ?_).trans ?_
      · rw [Set.mem_Ici, Nat.cast_add_one]
        linarith only [hn]
      · rw [Nat.cast_add_one]
        linarith only [Nat.lt_floor_add_one x]
      · rw [Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        gcongr
        linarith only [hx, Nat.floor_le hx0.le]
    have h4 := log_le_log (Gamma_pos_of_pos (by linarith only [hx0])) h3
    rw [log_mul (by positivity) (by positivity), log_mul two_ne_zero hx0.ne'] at h4
    have h5 := div_le_div_of_nonneg_right h4 hx0.le
    rw [add_div] at h5
    linarith only [h5]

end Real
