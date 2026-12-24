/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The rate of convergence of `(1 + U / n) ^ (-n / 2)`

The powers `(1 + U / n) ^ (-n / 2)` converge to `exp (-U / 2)` with an error that is
`U² / 4 * exp (-U / 2) / n` to first order. The left side is the Laplace transform of `χ²_n / n`
at `U / 2`.

## Main result

* `Real.tendsto_mul_one_add_div_rpow_sub_exp`.
-/

public section

open Filter Topology

/-- The logarithm of `(1 + U / n) ^ (-(n / 2))` differs from `-U / 2` by `U ^ 2 / (4 n)` to first
order. -/
private theorem tendsto_mul_half_sub_half_mul_log {U : ℝ} (hU : 0 ≤ U) :
    Tendsto (fun n : ℕ => (n : ℝ) * (U / 2 - n / 2 * Real.log (1 + U / n))) atTop
      (𝓝 (U ^ 2 / 4)) := by
  have hdiv := tendsto_const_div_atTop_nhds_zero_nat U
  have hb : Tendsto (fun n : ℕ => U ^ 2 / 2 * (U / n / (1 - U / n))) atTop (𝓝 0) := by
    simpa using (hdiv.div (hdiv.const_sub 1) (by norm_num)).const_mul (U ^ 2 / 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_gt_atTop 0, hdiv.eventually_lt_const one_pos] with n hn hlt
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have habs : |-(U / n)| = U / n := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have h := Real.abs_log_sub_add_sum_range_le (x := -(U / n)) (by rwa [habs]) 2
  rw [habs, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h1 : (n : ℝ) * (U / 2 - n / 2 * Real.log (1 + U / n)) - U ^ 2 / 4 =
      -((n : ℝ) ^ 2 / 2) * (0 + (-(U / n)) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) +
        (-(U / n)) ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) + Real.log (1 + U / n)) := by
    push_cast
    field_simp
    ring
  have h2 : |-((n : ℝ) ^ 2 / 2)| = (n : ℝ) ^ 2 / 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [h1, Real.norm_eq_abs, abs_mul, h2]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [div_pow]
  field_simp

/-- The error of `(1 + U / n) ^ (-n / 2) ≈ exp (-U / 2)` to first order in `1 / n`. -/
theorem Real.tendsto_mul_one_add_div_rpow_sub_exp {U : ℝ} (hU : 0 ≤ U) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((1 + U / n) ^ (-((n : ℝ) / 2)) - Real.exp (-(U / 2)))) atTop
      (𝓝 (U ^ 2 / 4 * Real.exp (-(U / 2)))) := by
  have hlog := tendsto_mul_half_sub_half_mul_log hU
  have hzero : Tendsto (fun n : ℕ => U / 2 - n / 2 * Real.log (1 + U / n)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_nhds_zero_nat.mul hlog
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  have hexp : Tendsto (fun n : ℕ => (n : ℝ) *
      (Real.exp (U / 2 - n / 2 * Real.log (1 + U / n)) - 1)) atTop (𝓝 (U ^ 2 / 4)) := by
    have hsq := hlog.mul hzero
    rw [mul_zero] at hsq
    have hrem : Tendsto (fun n : ℕ => (n : ℝ) *
        (Real.exp (U / 2 - n / 2 * Real.log (1 + U / n)) - 1 -
          (U / 2 - n / 2 * Real.log (1 + U / n)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hsq
      filter_upwards [(tendsto_zero_iff_abs_tendsto_zero _).1 hzero |>.eventually_le_const one_pos]
        with n hn
      refine (abs_mul _ _).trans_le ?_
      rw [Nat.abs_cast, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hn) n.cast_nonneg
    simpa [mul_sub] using hrem.add hlog
  refine (hexp.mul_const (Real.exp (-(U / 2)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : 0 < 1 + U / (n : ℝ) := by positivity
  have hrpow : Real.exp (U / 2 - n / 2 * Real.log (1 + U / n)) * Real.exp (-(U / 2)) =
      (1 + U / n) ^ (-((n : ℝ) / 2)) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]
    congr 1
    ring
  rw [← hrpow]
  ring

end
