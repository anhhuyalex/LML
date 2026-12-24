/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Nat.ChooseDifference
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The rates of the cavity method with `k` removed sites

In the per-clause representation of the diluted model (Exercise 6.2.3) every `p`-subset of the
`N` sites carries a Poisson count of mean `lam`, so that `γ = lam C(N - 1, p - 1)`.  Removing `k`
sites leaves the `(N - k)`-site model with rate `γ_- = lam C(N - k - 1, p - 1)` (Talagrand (6.71)),
and the clauses meeting the removed sites carry a Poisson number `r` of terms of mean
`lam (C(N, p) - C(N - k, p)) = E r` (6.74).  The book bounds both by (6.75), (6.76),
`γ - γ_- ≤ 2 k p γ / N` and `E r ≤ 2 k γ`; the counting fact
`Nat.choose_le_choose_sub_add_mul_choose` gives them without the assumption `N ≥ 2 k p` and with
the constants `k p γ / N` and `k γ`.

## Main declarations

* `SpinGlasses.mul_sub_le_mul_mul_of_choose`: `N (γ - γ_-) ≤ k p γ`.
* `SpinGlasses.cavity_rates_spec`: the same for nonnegative rates, with `γ_- ≤ γ` and the smallness
  condition of Lemma 6.4.7.
* `SpinGlasses.mul_choose_sub_choose_le`: `lam (C(N, p) - C(N - k, p)) ≤ k γ`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.71), (6.74)–(6.76),
  Exercise 6.2.3.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace SpinGlasses

/-- **(6.71), (6.75).** Removing `k` of `N ≥ 2` sites lowers the rate `γ = lam C(N - 1, p - 1)` by
at most `k p γ / N`: `N (γ - γ_-) ≤ k p γ`, where `γ_- = lam C(N - k - 1, p - 1)`. -/
theorem mul_sub_le_mul_mul_of_choose {N p k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hp : 1 ≤ p)
    (hN : 2 ≤ N) :
    (N : ℝ) * (lam * (N - 1).choose (p - 1) - lam * (N - k - 1).choose (p - 1)) ≤
      k * p * (lam * (N - 1).choose (p - 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmono : (N - k - 1).choose (p - 1) ≤ (N - 1).choose (p - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hmono' : ((N - k - 1).choose (p - 1) : ℝ) ≤ (N - 1).choose (p - 1) := by
    exact_mod_cast hmono
  have hc0 : (0 : ℝ) ≤ ((N - k - 1).choose (p - 1) : ℝ) := Nat.cast_nonneg _
  have hcc : 0 ≤ ((N - 1).choose (p - 1) : ℝ) := Nat.cast_nonneg _
  suffices h : (N : ℝ) * (((N - 1).choose (p - 1) : ℝ) - ((N - k - 1).choose (p - 1) : ℝ)) ≤
      k * p * ((N - 1).choose (p - 1) : ℝ) by
    nlinarith [mul_le_mul_of_nonneg_left h hlam]
  by_cases hp1 : p = 1
  · subst hp1
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, sub_self, mul_zero]
    positivity
  have h1 := Nat.choose_le_choose_sub_add_mul_choose (N - 1) (p - 1) k
  have hsub : N - 1 - k = N - k - 1 := by omega
  rw [hsub] at h1
  have h1' : ((N - 1).choose (p - 1) : ℝ) ≤ ((N - k - 1).choose (p - 1) : ℝ) +
      k * ((N - 1 - 1).choose (p - 1 - 1) : ℝ) := by exact_mod_cast h1
  have hid := Nat.add_one_mul_choose_eq (N - 1 - 1) (p - 1 - 1)
  have e1 : N - 1 - 1 + 1 = N - 1 := by omega
  have e2 : p - 1 - 1 + 1 = p - 1 := by omega
  rw [e1, e2] at hid
  have hid' : ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1).choose (p - 1 - 1) : ℝ) =
      ((N - 1).choose (p - 1) : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hid
  have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hp1' : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp]; simp
  rw [hN1, hp1'] at hid'
  have hN1' : (0 : ℝ) ≤ N - 1 := by rw [← hN1]; exact Nat.cast_nonneg _
  have key : ((N : ℝ) - 1) * (((N - 1).choose (p - 1) : ℝ) - ((N - k - 1).choose (p - 1) : ℝ)) ≤
      k * (p - 1) * ((N - 1).choose (p - 1) : ℝ) := by
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h1') hN1'
    nlinarith
  nlinarith

/-- **The rates of one cavity step.** Let `γ = lam C(N - 1, q)` be the rate of the system and
`γ_- = lam C(N - k - 1, q)` the rate after the removal of `k` sites. Then `γ_- ≤ γ`, the condition
`16 γ₀ (q + 1) E S e^{4S} ≤ 1` with `γ ≤ γ₀` gives the smallness condition of Lemma 6.4.7, and
`N (γ - γ_-) ≤ k (q + 1) γ`. The rate `γ` is written as `γ_- + (γ - γ_-)` in the last two, as
Lemma 6.4.7 needs it. -/
theorem cavity_rates_spec {T : Type*} [MeasurableSpace T] {ν : Measure T} {S : T → ℝ}
    (hS0 : ∀ t, 0 ≤ S t) (hU : Integrable (fun t => S t * Real.exp (4 * S t)) ν) {N q k : ℕ}
    (hN : 2 ≤ N) {lam γ γs : ℝ≥0} {γ₀ : ℝ} (hγ : (lam : ℝ) * (N - 1).choose q = γ)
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
    simpa using mul_sub_le_mul_mul_of_choose (N := N) (p := q + 1) (k := k) lam.val_nonneg
        (by omega) hN

/-- **(6.74), (6.76).** The mean number `E r = lam (C(N, p) - C(N - k, p))` of terms that meet the
`k` removed sites is at most `k γ`, where `γ = lam C(N - 1, p - 1)`. -/
theorem mul_choose_sub_choose_le {N p k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    lam * ((N.choose p : ℝ) - ((N - k).choose p : ℝ)) ≤ k * (lam * (N - 1).choose (p - 1)) := by
  have h : (N.choose p : ℝ) ≤ ((N - k).choose p : ℝ) + k * ((N - 1).choose (p - 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose_sub_add_mul_choose N p k
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h) hlam]

end SpinGlasses
