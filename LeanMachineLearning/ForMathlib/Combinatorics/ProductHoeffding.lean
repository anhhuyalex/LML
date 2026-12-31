/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Hoeffding's inequality for a product of finite sets, by counting

For functions `l i` with values in `[-1, 1]` and sum zero on finite sets, few elements `k` of the
product of the sets have a sum `∑ i, l i (k i)` that is far from zero. The statement counts elements
and uses no probability measure; for a type without elements it holds trivially.

## Main results

* `Fintype.card_filter_lt_sum_le`: the bound for large positive sums.
* `Fintype.card_filter_lt_abs_sum_le`: the bound for large absolute values.
-/

public section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  {l : ∀ i, m i → ℝ}

/-- **Hoeffding's inequality for a product of finite sets**, by counting: if `|l i k| ≤ 1` and
`∑ k, l i k = 0` for every `i`, then a proportion of at most `exp (- n ρ² / 2)` of the functions `k`
satisfies `∑ i, l i (k i) > n ρ`, where `n` is the number of indices `i` and `ρ ≥ 0`. -/
theorem Fintype.card_filter_lt_sum_le (hl : ∀ i k, |l i k| ≤ 1) (h0 : ∀ i, ∑ k, l i k = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun k : ∀ i, m i => Fintype.card ι * ρ < ∑ i, l i (k i)).card : ℝ) ≤
      Fintype.card (∀ i, m i) * Real.exp (-(Fintype.card ι * ρ ^ 2 / 2)) := by
  have h1 (i : ι) : ∑ k, Real.exp (ρ * l i k) ≤ Fintype.card (m i) * Real.exp (ρ ^ 2 / 2) := by
    calc ∑ k, Real.exp (ρ * l i k) ≤ ∑ k, (Real.cosh ρ + l i k * Real.sinh ρ) :=
          Finset.sum_le_sum fun k _ => by
            rw [mul_comm]
            exact Real.exp_mul_le_cosh_add_mul_sinh (hl i k) ρ
      _ = Fintype.card (m i) * Real.cosh ρ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, h0]
          simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq ρ) (by positivity)
  calc ((Finset.univ.filter fun k : ∀ i, m i => Fintype.card ι * ρ < ∑ i, l i (k i)).card : ℝ)
      = ∑ k : ∀ i, m i, if Fintype.card ι * ρ < ∑ i, l i (k i) then (1 : ℝ) else 0 := by simp
    _ ≤ ∑ k : ∀ i, m i, Real.exp (-(Fintype.card ι * ρ ^ 2)) * ∏ i, Real.exp (ρ * l i (k i)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
        split_ifs with h
        · exact Real.one_le_exp (by nlinarith)
        · positivity
    _ = Real.exp (-(Fintype.card ι * ρ ^ 2)) * ∏ i, ∑ k, Real.exp (ρ * l i k) := by
        rw [← Finset.mul_sum, Fintype.prod_sum fun i k => Real.exp (ρ * l i k)]
    _ ≤ Real.exp (-(Fintype.card ι * ρ ^ 2)) *
          ∏ i, (Fintype.card (m i) * Real.exp (ρ ^ 2 / 2)) := by
        gcongr with i
        exact h1 i
    _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_natCast_mul,
          Finset.card_univ, Fintype.card_pi, Nat.cast_prod]
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- The two-sided form of `Fintype.card_filter_lt_sum_le`: a proportion of at most
`2 exp (- n ρ² / 2)` of the functions `k` satisfies `|∑ i, l i (k i)| > n ρ`. -/
theorem Fintype.card_filter_lt_abs_sum_le (hl : ∀ i k, |l i k| ≤ 1) (h0 : ∀ i, ∑ k, l i k = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun k : ∀ i, m i => Fintype.card ι * ρ < |∑ i, l i (k i)|).card : ℝ) ≤
      2 * Fintype.card (∀ i, m i) * Real.exp (-(Fintype.card ι * ρ ^ 2 / 2)) := by
  classical
  have h1 := Fintype.card_filter_lt_sum_le hl h0 hρ
  have h2 := Fintype.card_filter_lt_sum_le (l := fun i k => -l i k) (by simpa using hl)
    (by simpa using h0) hρ
  simp only [lt_abs, ← Finset.sum_neg_distrib]
  rw [Finset.filter_or]
  refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
  push_cast
  linarith
