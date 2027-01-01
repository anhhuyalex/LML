/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The truncated mean of a Poisson variable

* `ProbabilityTheory.integral_min_div_poissonMeasure`: if `N` is Poisson with mean `n`, then
  `𝔼 min (N / n) 1 = 1 - exp (-n) n ^ n / n!`.
* `ProbabilityTheory.one_sub_exp_neg_one_le_integral_min_div_poissonMeasure`: this is at least
  `1 - exp (-1)`.
* `Real.natCast_pow_self_le_factorial_mul_exp`: `n ^ n ≤ n! exp (n - 1)`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- `n ^ n ≤ n! exp (n - 1)` for `n ≥ 1`, with equality for `n = 1`. -/
theorem Real.natCast_pow_self_le_factorial_mul_exp {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) ^ n ≤ n.factorial * Real.exp (n - 1) := by
  induction n, Nat.one_le_iff_ne_zero.2 hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h1 : ((k : ℝ) + 1) ^ k ≤ k ^ k * Real.exp 1 := by
      have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (k : ℝ))) k
      rw [← Real.exp_natCast_mul, mul_one_div_cancel hk0.ne'] at h
      calc ((k : ℝ) + 1) ^ k = k ^ k * (1 / k + 1) ^ k := by
            rw [← mul_pow]
            congr 1
            field_simp
            ring
        _ ≤ _ := by gcongr
    calc ((k + 1 : ℕ) : ℝ) ^ (k + 1) = (k + 1) * (k + 1) ^ k := by push_cast; ring
      _ ≤ (k + 1) * (k ^ k * Real.exp 1) := by gcongr
      _ ≤ (k + 1) * (k.factorial * Real.exp (k - 1) * Real.exp 1) := by
          gcongr; exact ih (by lia)
      _ = (k + 1).factorial * Real.exp (((k + 1 : ℕ) : ℝ) - 1) := by
          rw [mul_assoc, ← Real.exp_add, Nat.factorial_succ]; push_cast; ring_nf

/-- The mean of `min (N / n) 1` is `1 - exp (-n) n ^ n / n!` for a Poisson variable `N` with mean
`n ≥ 1`. -/
theorem ProbabilityTheory.integral_min_div_poissonMeasure {n : ℕ} (hn : n ≠ 0) :
    ∫ k, min ((k : ℝ) / n) 1 ∂(poissonMeasure n) =
      1 - Real.exp (-n) * n ^ n / n.factorial := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hint : Integrable (fun k : ℕ ↦ if k < n then 1 - (k : ℝ) / n else 0) (poissonMeasure n) := by
    refine .of_bound (C := 1) (by fun_prop) (.of_forall fun k ↦ ?_)
    split_ifs with h
    · have : (k : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast h.le)
      rw [Real.norm_of_nonneg (by linarith)]; linarith [show 0 ≤ (k : ℝ) / n by positivity]
    · simp
  have h1 (k : ℕ) : min ((k : ℝ) / n) 1 = 1 - if k < n then 1 - (k : ℝ) / n else 0 := by
    split_ifs with h
    · rw [min_eq_left ((div_le_one hn0).2 (by exact_mod_cast h.le))]; ring
    · rw [min_eq_right ((one_le_div hn0).2 (by exact_mod_cast not_lt.1 h))]; ring
  have htel (m : ℕ) : ∑ k ∈ range m, (1 - (k : ℝ) / n) * ((n : ℝ) ^ k / k.factorial) =
      m * ((n : ℝ) ^ m / m.factorial) / n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  simp_rw [h1]
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  congr 1
  rw [integral_poissonMeasure, tsum_eq_sum (s := range n) fun k hk ↦ by
    simp [not_lt.2 (not_lt.1 (mt mem_range.2 hk))]]
  have h2 : ∀ k ∈ range n, (Real.exp (-(n : ℝ≥0)) * ((n : ℝ≥0) : ℝ) ^ k / k.factorial) •
      (if k < n then 1 - (k : ℝ) / n else 0) =
      Real.exp (-n) * ((1 - (k : ℝ) / n) * ((n : ℝ) ^ k / k.factorial)) := fun k hk ↦ by
    rw [ite_eq_left (mem_range.1 hk), smul_eq_mul, NNReal.coe_natCast]
    ring
  rw [sum_congr rfl h2, ← mul_sum, htel]
  field_simp

/-- The mean of `min (N / n) 1` is at least `1 - exp (-1)` for a Poisson variable `N` with mean
`n ≥ 1`. -/
theorem ProbabilityTheory.one_sub_exp_neg_one_le_integral_min_div_poissonMeasure {n : ℕ}
    (hn : n ≠ 0) :
    1 - Real.exp (-1) ≤ ∫ k, min ((k : ℝ) / n) 1 ∂(poissonMeasure n) := by
  rw [integral_min_div_poissonMeasure hn]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-n) * (n : ℝ) ^ n ≤ Real.exp (-n) * (n.factorial * Real.exp (n - 1)) := by
        gcongr
        exact Real.natCast_pow_self_le_factorial_mul_exp hn
    _ = Real.exp (-n) * Real.exp (n - 1) * n.factorial := by ring
    _ = Real.exp (-1) * n.factorial := by rw [← Real.exp_add]; ring_nf
