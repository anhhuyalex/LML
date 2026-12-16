/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Plugging the mean into a log-mean-exponential

For a finite probability vector `p`, a bounded observable `t` and a function `g` that is
`L`-Lipschitz on `[-K, K]`, the logarithm of the average of `exp (g t)` is close to `g` evaluated
at the average of `t`:
`|log ∑ p x exp (g (t x)) - g (∑ p x t x)| ≤ L exp (2 L K) √(Var_p t)`.
Jensen's inequality gives the lower bound `∑ p g(t) ≥ g(⟨t⟩) - L ⟨|t - ⟨t⟩|⟩`, and the convexity
estimate `exp y ≤ 1 + y exp y` the upper bound.  This is the step of Krzakala--Zdeborová,
Exercise 2.2 (3), that turns the cavity formula into a statement about the mean magnetization once
the Gibbs variance is small.

* `abs_log_sum_mul_exp_sub_le`: the bound in terms of the mean absolute deviation.
* `abs_log_sum_mul_exp_sub_le_sqrt`: the bound in terms of the variance.
-/

@[expose] public section

open Finset

namespace Gibbs

variable {α : Type*} [Fintype α] {p : α → ℝ} {t : α → ℝ} {g : ℝ → ℝ} {K L : ℝ}

/-- The bound `exp y ≤ 1 + y exp y`. -/
theorem exp_le_one_add_mul_exp (y : ℝ) : Real.exp y ≤ 1 + y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y]

/-- The mean of a variable bounded by `K` under a probability vector is bounded by `K`. -/
theorem abs_sum_mul_le (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (ht : ∀ x, |t x| ≤ K) :
    |∑ x, p x * t x| ≤ K :=
  calc |∑ y, p y * t y| ≤ ∑ y, |p y * t y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, p y * K := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hp0 y)]
        exact mul_le_mul_of_nonneg_left (ht y) (hp0 y)
    _ = K := by rw [← Finset.sum_mul, hp1, one_mul]

/-- The variance of `t` under a probability vector `p` is the average squared deviation. -/
theorem sum_mul_sub_mean_sq_eq (hp1 : ∑ x, p x = 1) :
    ∑ x, p x * (t x - ∑ y, p y * t y) ^ 2 = ∑ x, p x * t x ^ 2 - (∑ x, p x * t x) ^ 2 := by
  set m : ℝ := ∑ y, p y * t y with hm
  have : ∀ x, p x * (t x - m) ^ 2 = p x * t x ^ 2 - 2 * m * (p x * t x) + m ^ 2 * p x :=
    fun x => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1,
    ← hm]
  ring

/-- The variance `∑ p t² - (∑ p t)²` under a probability vector is nonnegative. -/
theorem sum_mul_sq_sub_sq_nonneg (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    0 ≤ ∑ x, p x * t x ^ 2 - (∑ x, p x * t x) ^ 2 := by
  rw [← sum_mul_sub_mean_sq_eq hp1]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (sq_nonneg _)

/-- The variance of a variable bounded by `K` under a probability vector is at most `K ^ 2`. -/
theorem sum_mul_sq_sub_sq_le (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (ht : ∀ x, |t x| ≤ K) :
    ∑ x, p x * t x ^ 2 - (∑ x, p x * t x) ^ 2 ≤ K ^ 2 := by
  have h1 : ∑ x, p x * t x ^ 2 ≤ ∑ x, p x * K ^ 2 := Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (by simpa using sq_le_sq.2 ((ht x).trans (le_abs_self K))) (hp0 x)
  rw [← Finset.sum_mul, hp1, one_mul] at h1
  nlinarith [sq_nonneg (∑ x, p x * t x)]

/-- **Plugging the mean into a log-mean-exponential** (mean absolute deviation form). If `p` is a
probability vector, `|t| ≤ K`, and `g` is `L`-Lipschitz on `[-K, K]`, then
`|log ∑ p exp (g t) - g (∑ p t)| ≤ L exp (2 L K) ∑ p |t - ∑ p t|`. -/
theorem abs_log_sum_mul_exp_sub_le (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hL : 0 ≤ L)
    (ht : ∀ x, |t x| ≤ K)
    (hg : ∀ a b, |a| ≤ K → |b| ≤ K → |g a - g b| ≤ L * |a - b|) :
    |Real.log (∑ x, p x * Real.exp (g (t x))) - g (∑ x, p x * t x)| ≤
      L * Real.exp (2 * L * K) * ∑ x, p x * |t x - ∑ y, p y * t y| := by
  set m : ℝ := ∑ y, p y * t y with hm
  have hK : 0 ≤ K := by
    obtain ⟨x, -⟩ : (Finset.univ : Finset α).Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := p) (by rw [hp1]; exact one_ne_zero)
    exact (abs_nonneg _).trans (ht x)
  have hmK : |m| ≤ K := abs_sum_mul_le hp0 hp1 ht
  set D : α → ℝ := fun x => |t x - m| with hD
  have hD0 : ∀ x, 0 ≤ D x := fun x => abs_nonneg _
  have hD2 : ∀ x, D x ≤ 2 * K := fun x => by
    have := abs_sub (t x) m
    simp only [hD]; linarith [ht x, hmK]
  set E : ℝ := ∑ x, p x * D x with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (hD0 x)
  have hgD : ∀ x, |g (t x) - g m| ≤ L * D x := fun x => hg _ _ (ht x) hmK
  set C : ℝ := L * Real.exp (2 * L * K) with hC
  have hC0 : 0 ≤ C := by positivity
  -- upper bound
  have hup : ∀ x, Real.exp (g (t x)) ≤ Real.exp (g m) * (1 + C * D x) := fun x => by
    have h1 : Real.exp (g (t x)) ≤ Real.exp (g m) * Real.exp (L * D x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hgD x)).2])
    have h2 : Real.exp (L * D x) ≤ 1 + C * D x := by
      refine (exp_le_one_add_mul_exp _).trans ?_
      have : Real.exp (L * D x) ≤ Real.exp (2 * L * K) := Real.exp_le_exp.2 (by
        nlinarith [hD2 x, hL])
      have h3 : 0 ≤ L * D x := mul_nonneg hL (hD0 x)
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hsum_up : ∑ x, p x * Real.exp (g (t x)) ≤ Real.exp (g m) * (1 + C * E) := by
    calc ∑ x, p x * Real.exp (g (t x)) ≤ ∑ x, p x * (Real.exp (g m) * (1 + C * D x)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hup x) (hp0 x)
      _ = Real.exp (g m) * (1 + C * E) := by
          have : ∀ x, p x * (Real.exp (g m) * (1 + C * D x)) =
              Real.exp (g m) * p x + Real.exp (g m) * C * (p x * D x) := fun x => by ring
          simp_rw [this]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1]
          ring
  -- lower bound (Jensen)
  set c : ℝ := ∑ x, p x * g (t x) with hc
  have hlow : Real.exp c ≤ ∑ x, p x * Real.exp (g (t x)) := by
    calc Real.exp c = ∑ x, p x * (Real.exp c * (1 + (g (t x) - c))) := by
          have : ∀ x, p x * (Real.exp c * (1 + (g (t x) - c))) =
              Real.exp c * p x + Real.exp c * (p x * g (t x)) - Real.exp c * c * p x :=
            fun x => by ring
          simp_rw [this]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, hp1, ← hc]
          ring
      _ ≤ ∑ x, p x * Real.exp (g (t x)) := Finset.sum_le_sum fun x _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hp0 x)
          have h1 := Real.add_one_le_exp (g (t x) - c)
          have h2 : Real.exp (g (t x)) = Real.exp c * Real.exp (g (t x) - c) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hSpos : 0 < ∑ x, p x * Real.exp (g (t x)) := lt_of_lt_of_le (Real.exp_pos c) hlow
  have hlog_low : c ≤ Real.log (∑ x, p x * Real.exp (g (t x))) := by
    rw [← Real.exp_le_exp, Real.exp_log hSpos]; exact hlow
  have hc_low : g m - L * E ≤ c := by
    calc g m - L * E = ∑ x, p x * (g m - L * D x) := by
          have : ∀ x, p x * (g m - L * D x) = g m * p x - L * (p x * D x) := fun x => by ring
          simp_rw [this]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1]
          ring
      _ ≤ c := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.1 (hgD x)).1]) (hp0 x)
  have hLC : L ≤ C := by
    have : 1 ≤ Real.exp (2 * L * K) := Real.one_le_exp (by positivity)
    nlinarith
  have hlog_up : Real.log (∑ x, p x * Real.exp (g (t x))) ≤ g m + C * E := by
    have hpos : 0 < Real.exp (g m) * (1 + C * E) := by positivity
    have h1 := Real.log_le_log hSpos hsum_up
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + C * E by positivity)
    linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hLC hE0]
  · linarith

/-- **Plugging the mean into a log-mean-exponential** (variance form). Under the assumptions of
`abs_log_sum_mul_exp_sub_le`,
`|log ∑ p exp (g t) - g (∑ p t)| ≤ L exp (2 L K) √(∑ p t² - (∑ p t)²)`. -/
theorem abs_log_sum_mul_exp_sub_le_sqrt (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hL : 0 ≤ L)
    (ht : ∀ x, |t x| ≤ K)
    (hg : ∀ a b, |a| ≤ K → |b| ≤ K → |g a - g b| ≤ L * |a - b|) :
    |Real.log (∑ x, p x * Real.exp (g (t x))) - g (∑ x, p x * t x)| ≤
      L * Real.exp (2 * L * K) *
        Real.sqrt (∑ x, p x * t x ^ 2 - (∑ x, p x * t x) ^ 2) := by
  refine (abs_log_sum_mul_exp_sub_le hp0 hp1 hL ht hg).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set m : ℝ := ∑ y, p y * t y with hm
  set E : ℝ := ∑ x, p x * |t x - m| with hE
  have hvar : ∑ x, p x * |t x - m| ^ 2 = ∑ x, p x * t x ^ 2 - m ^ 2 := by
    simpa only [sq_abs] using sum_mul_sub_mean_sq_eq (t := t) hp1
  have hE2 : E ^ 2 ≤ ∑ x, p x * |t x - m| ^ 2 := by
    have h0 : 0 ≤ ∑ x, p x * (|t x - m| - E) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (sq_nonneg _)
    have : ∀ x, p x * (|t x - m| - E) ^ 2 =
        p x * |t x - m| ^ 2 - 2 * E * (p x * |t x - m|) + E ^ 2 * p x := fun x => by ring
    simp_rw [this] at h0
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1,
      ← hE] at h0
    nlinarith
  exact Real.le_sqrt_of_sq_le (by rw [← hvar]; exact hE2)

end Gibbs
