/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Nat.ChooseDifference
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The rates of the cavity method with `k` removed sites

In the per-clause representation of the diluted model (Exercise 6.2.3) every `p`-subset of the
`N` sites carries a Poisson count of mean `lam`, so that `γ = lam C(N - 1, p - 1)`.  Removing `k`
sites leaves the `(N - k)`-site model with rate `γ_- = lam C(N - k - 1, p - 1)` (Talagrand (6.71)),
and the clauses meeting the removed sites carry a Poisson number `r` of terms of mean
`lam (C(N, p) - C(N - k, p)) = E r` (6.74).  The book bounds both by (6.75), (6.76),
`γ - γ_- ≤ 2 k p γ / N` and `E r ≤ 2 k γ`; the counting fact
`Nat.choose_le_choose_sub_add_mul_choose` gives them without the assumption `N ≥ 2 k p` and with
the constants `k p γ / N` and `k γ`: see `Nat.mul_sub_le_mul_mul_of_choose` and
`Nat.mul_choose_sub_choose_le` in the same `ForMathlib` file.

## Main declarations

* `SpinGlasses.cavity_rates_spec`: `γ_- ≤ γ`, `N (γ - γ_-) ≤ k p γ` for nonnegative rates, and the
  smallness condition of Lemma 6.4.7.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.71), (6.74)–(6.76),
  Exercise 6.2.3.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace SpinGlasses

/-- **The rates of one cavity step.** Let `γ = lam C(N - 1, q)` be the rate of the system and
`γ_- = lam C(N - k - 1, q)` the rate after the removal of `k` sites. Then `γ_- ≤ γ`, the condition
`16 γ₀ (q + 1) E S e^{4S} ≤ 1` with `γ ≤ γ₀` gives the smallness condition of Lemma 6.4.7, and
`N (γ - γ_-) ≤ k (q + 1) γ`. The rate `γ` is written as `γ_- + (γ - γ_-)` in the last two, as
Lemma 6.4.7 needs it. -/
theorem cavity_rates_spec {T : Type*} [MeasurableSpace T] {ν : Measure T} {S : T → ℝ}
    (hS0 : ∀ t, 0 ≤ S t) (hU : Integrable (fun t => S t * Real.exp (4 * S t)) ν) {N q k : ℕ}
    {lam γ γs : ℝ≥0} {γ₀ : ℝ} (hγ : (lam : ℝ) * (N - 1).choose q = γ)
    (hγ₀ : (γ : ℝ) ≤ γ₀) (hγs : (lam : ℝ) * (N - k - 1).choose q = γs)
    (hsmall : 16 * γ₀ * ((q + 1 : ℕ) : ℝ) * ∫ t, S t * Real.exp (4 * S t) ∂ν ≤ 1) :
    γs ≤ γ ∧
      4 * (γs + (γ - γs) : ℝ≥0) * ((q : ℝ) + 1) * ∫ t, S t * Real.exp (2 * S t) ∂ν ≤ 1 ∧
      (N : ℝ) * ((γ - γs : ℝ≥0) : ℝ) ≤ k * ((q : ℝ) + 1) * ((γs + (γ - γs) : ℝ≥0) : ℝ) := by
  have hγ0 : (0 : ℝ) ≤ γ := γ.val_nonneg
  have hγsγ : γs ≤ γ := by
    rw [← NNReal.coe_le_coe, ← hγ, ← hγs]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (by omega))
        lam.val_nonneg
  refine ⟨hγsγ, ?_, ?_⟩
  · rw [add_tsub_cancel_of_le hγsγ]
    have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    refine mul_integral_mul_exp_mul_le_of_le (c' := 16 * γ₀ * ((q : ℝ) + 1)) (ae_of_all _ hS0)
      (by norm_num) hU (by positivity) ?_ (by simpa using hsmall)
    nlinarith [mul_le_mul_of_nonneg_right hγ₀ hq1, mul_nonneg (hγ0.trans hγ₀) hq1]
  · rw [add_tsub_cancel_of_le hγsγ, NNReal.coe_sub hγsγ, ← hγ, ← hγs]
    simpa using Nat.mul_sub_le_mul_mul_of_choose (N := N) (p := q + 1) (k := k) lam.val_nonneg

end SpinGlasses
