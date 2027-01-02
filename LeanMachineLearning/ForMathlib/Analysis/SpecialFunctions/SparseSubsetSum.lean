/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
import LeanMachineLearning.ForMathlib.Data.Nat.ChooseLeExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A sum over the small subsets of a finite set

There are `n.choose k ≤ exp (k log (e n / k))` subsets with `k` of `n` elements. If each has the
weight `exp (-c √(k n))`, then the weight wins for `k ≤ ε n` with a small `ε`, because
`√u log (e / u) → 0` as `u → 0`.

## Main results

* `Real.exists_forall_sqrt_mul_one_sub_log_le`: the choice of `ε`.
* `sum_choose_mul_exp_neg_le`: the bound for the sum.
-/

public section

open Real Finset Filter
open scoped Topology

/-- `√u * log (e / u)` tends to zero as `u → 0`, so it is at most `c` on an interval `(0, ε]`. -/
theorem Real.exists_forall_sqrt_mul_one_sub_log_le {c : ℝ} (hc : 0 < c) :
    ∃ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioc 0 ε, √u * (1 - log u) ≤ c := by
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero (one_half_pos (α := ℝ))
  have h2 : Tendsto (fun u : ℝ => √u * (1 - log u)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun u : ℝ => √u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := h3.sub h1
    rw [sub_zero] at h4
    refine h4.congr fun u => ?_
    rw [← sqrt_eq_rpow]
    ring
  obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h2.eventually_le_const hc)
  exact ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩,
    fun u hu => h ⟨hu.1, hu.2.trans (min_le_left _ _)⟩⟩

/-- **A union bound over the sets of at most `ε n` places.** Each `k`-element set has probability at
most `exp (-c √(k n))`. If `ε` is small, the sum over the nonempty sets with at most `ε n` elements
is at most `n * exp (-(c / 2) * √n)`. -/
theorem sum_choose_mul_exp_neg_le {c ε : ℝ} (hc : 0 < c)
    (hε : ∀ u ∈ Set.Ioc 0 ε, √u * (1 - log u) ≤ c / 2) (n : ℕ) :
    ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ ε * n), (n.choose k : ℝ) * exp (-c * √(k * n)) ≤
      n * exp (-(c / 2) * √n) := by
  have h (k : ℕ) (hk : k ∈ (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ ε * n)) :
      (n.choose k : ℝ) * exp (-c * √(k * n)) ≤ exp (-(c / 2) * √n) := by
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hn0 : (0 : ℝ) < n := hk0.trans_le (by exact_mod_cast hkn)
    have h1 := hε (k / n) ⟨by positivity, (div_le_iff₀ hn0).2 hk2⟩
    have h2 : (k : ℝ) = √(k * n) * √(k / n) := by
      rw [← sqrt_mul (by positivity), show (k : ℝ) * n * (k / n) = k ^ 2 by field_simp,
        sqrt_sq hk0.le]
    have h3 : (n.choose k : ℝ) ≤ exp (c / 2 * √(k * n)) := by
      refine Nat.cast_choose_le_exp_of_exp_one_mul_div_le n (l := 1 - log (k / n)) ?_ ?_
      · rw [exp_sub, exp_log (by positivity)]
        exact (by field_simp : exp 1 * n / k = exp 1 / (k / n)).le
      · calc (k : ℝ) * (1 - log (k / n)) = √(k * n) * (√(k / n) * (1 - log (k / n))) := by
              rw [← mul_assoc, ← h2]
          _ ≤ √(k * n) * (c / 2) := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)
          _ = c / 2 * √(k * n) := mul_comm _ _
    have h4 : √n ≤ √(k * n) :=
      sqrt_le_sqrt (le_mul_of_one_le_left hn0.le (by exact_mod_cast hk1))
    calc (n.choose k : ℝ) * exp (-c * √(k * n))
        ≤ exp (c / 2 * √(k * n)) * exp (-c * √(k * n)) :=
          mul_le_mul_of_nonneg_right h3 (exp_pos _).le
      _ = exp (-(c / 2) * √(k * n)) := by rw [← exp_add]; ring_nf
      _ ≤ exp (-(c / 2) * √n) := exp_le_exp.2 (by nlinarith)
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
