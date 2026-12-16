/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity

/-!
# Plugging the mean into a log-mean-exponential

For a probability measure `μ`, a bounded observable `t` and a function `g` that is `L`-Lipschitz
on `[-K, K]`, the logarithm of the average of `exp (g t)` is close to `g` evaluated at the average
of `t`: `|log ∫ exp (g t) - g (∫ t)| ≤ L exp (2 L K) √(Var_μ t)`.  Jensen's inequality gives the
lower bound `∫ g(t) ≥ g(⟨t⟩) - L ⟨|t - ⟨t⟩|⟩`, and the convexity estimate `exp y ≤ 1 + y exp y`
the upper bound.  The finite probability vectors of Gibbs measures are the case of the weighted
counting measure (`Measure.count.withDensity`).  This is the step of Krzakala--Zdeborová,
Exercise 2.2 (3), that turns the cavity formula into a statement about the mean magnetization once
the Gibbs variance is small.

* `abs_log_integral_exp_sub_le`, `abs_log_integral_exp_sub_le_sqrt_variance`: the bound for a
  probability measure, in terms of the mean absolute deviation and of the variance.
* `abs_log_sum_mul_exp_sub_le`, `abs_log_sum_mul_exp_sub_le_sqrt`: the same for a finite
  probability vector.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Gibbs

variable {α : Type*} [Fintype α] {p : α → ℝ} {t : α → ℝ} {g : ℝ → ℝ} {K L : ℝ}

/-- The bound `exp y ≤ 1 + y exp y`. -/
theorem exp_le_one_add_mul_exp (y : ℝ) : Real.exp y ≤ 1 + y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y]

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


section Measure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Ω → ℝ}

/-- **Plugging the mean into a log-mean-exponential** (mean absolute deviation form, for a
probability measure). If `|t| ≤ K` and `g` is `L`-Lipschitz on `[-K, K]`, then
`|log ∫ exp (g t) - g (∫ t)| ≤ L exp (2 L K) ∫ |t - ∫ t|`. -/
theorem abs_log_integral_exp_sub_le (htm : Measurable t) (hgt : Measurable fun ω => g (t ω))
    (hL : 0 ≤ L) (ht : ∀ ω, |t ω| ≤ K) (hg : ∀ a b, |a| ≤ K → |b| ≤ K → |g a - g b| ≤ L * |a - b|) :
    |Real.log (∫ ω, Real.exp (g (t ω)) ∂μ) - g (∫ ω, t ω ∂μ)| ≤
      L * Real.exp (2 * L * K) * ∫ ω, |t ω - ∫ ω', t ω' ∂μ| ∂μ := by
  have : Nonempty Ω := μ.nonempty_of_neZero
  set m : ℝ := ∫ ω, t ω ∂μ with hm
  have hK : 0 ≤ K := (abs_nonneg _).trans (ht (Classical.arbitrary Ω))
  have hti : Integrable t μ := Integrable.of_bound htm.aestronglyMeasurable K
    (ae_of_all _ fun ω => by simpa using ht ω)
  have hmK : |m| ≤ K := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := t) (C := K)
      (ae_of_all _ fun ω => by simpa using ht ω)
    simpa using this
  set D : Ω → ℝ := fun ω => |t ω - m| with hD
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => abs_nonneg _
  have hD2 : ∀ ω, D ω ≤ 2 * K := fun ω => by
    have := abs_sub (t ω) m
    simp only [hD]; linarith [ht ω, hmK]
  have hDm : Measurable D := (continuous_abs.measurable.comp (htm.sub_const m))
  have hDi : Integrable D μ := Integrable.of_bound hDm.aestronglyMeasurable (2 * K)
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hD0 ω)]; exact hD2 ω)
  set E : ℝ := ∫ ω, D ω ∂μ with hE
  have hE0 : 0 ≤ E := integral_nonneg hD0
  have hgD : ∀ ω, |g (t ω) - g m| ≤ L * D ω := fun ω => hg _ _ (ht ω) hmK
  have hgti : ∀ ω, |g (t ω)| ≤ |g m| + L * (2 * K) := fun ω => by
    have h1 : |g (t ω)| ≤ |g m| + |g (t ω) - g m| := by
      calc |g (t ω)| = |g m + (g (t ω) - g m)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [hgD ω, hD2 ω, mul_le_mul_of_nonneg_left (hD2 ω) hL]
  have hgtm : Measurable fun ω => g (t ω) := hgt
  have hgi : Integrable (fun ω => g (t ω)) μ := Integrable.of_bound hgtm.aestronglyMeasurable _
    (ae_of_all _ fun ω => by simpa using hgti ω)
  have hexpi : Integrable (fun ω => Real.exp (g (t ω))) μ :=
    Integrable.of_bound (Real.measurable_exp.comp hgtm).aestronglyMeasurable
      (Real.exp (|g m| + L * (2 * K))) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hgti ω)))
  set C : ℝ := L * Real.exp (2 * L * K) with hC
  have hC0 : 0 ≤ C := by positivity
  -- upper bound
  have hup : ∀ ω, Real.exp (g (t ω)) ≤ Real.exp (g m) * (1 + C * D ω) := fun ω => by
    have h1 : Real.exp (g (t ω)) ≤ Real.exp (g m) * Real.exp (L * D ω) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hgD ω)).2])
    have h2 : Real.exp (L * D ω) ≤ 1 + C * D ω := by
      refine (exp_le_one_add_mul_exp _).trans ?_
      have : Real.exp (L * D ω) ≤ Real.exp (2 * L * K) := Real.exp_le_exp.2 (by
        nlinarith [hD2 ω, hL])
      have h3 : 0 ≤ L * D ω := mul_nonneg hL (hD0 ω)
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hint_up : ∫ ω, Real.exp (g (t ω)) ∂μ ≤ Real.exp (g m) * (1 + C * E) := by
    calc ∫ ω, Real.exp (g (t ω)) ∂μ ≤ ∫ ω, Real.exp (g m) * (1 + C * D ω) ∂μ :=
          integral_mono hexpi ((integrable_const _).add (hDi.const_mul C) |>.const_mul _) hup
      _ = Real.exp (g m) * (1 + C * E) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hDi.const_mul C),
            integral_const_mul]
          simp [← hE]
  -- lower bound (Jensen)
  set c : ℝ := ∫ ω, g (t ω) ∂μ with hc
  have hlow : Real.exp c ≤ ∫ ω, Real.exp (g (t ω)) ∂μ := by
    have hgc : Integrable (fun ω => g (t ω) - c) μ := hgi.sub (integrable_const c)
    calc Real.exp c = ∫ ω, Real.exp c * (1 + (g (t ω) - c)) ∂μ := by
          rw [integral_const_mul, integral_add (integrable_const _) hgc,
            integral_sub hgi (integrable_const c)]
          simp [← hc]
      _ ≤ ∫ ω, Real.exp (g (t ω)) ∂μ := by
          refine integral_mono (((integrable_const _).add hgc).const_mul _) hexpi fun ω => ?_
          have h1 := Real.add_one_le_exp (g (t ω) - c)
          have h2 : Real.exp (g (t ω)) = Real.exp c * Real.exp (g (t ω) - c) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hSpos : 0 < ∫ ω, Real.exp (g (t ω)) ∂μ := lt_of_lt_of_le (Real.exp_pos c) hlow
  have hlog_low : c ≤ Real.log (∫ ω, Real.exp (g (t ω)) ∂μ) := by
    rw [← Real.exp_le_exp, Real.exp_log hSpos]; exact hlow
  have hc_low : g m - L * E ≤ c := by
    calc g m - L * E = ∫ ω, (g m - L * D ω) ∂μ := by
          rw [integral_sub (integrable_const _) (hDi.const_mul L), integral_const_mul]
          simp [← hE]
      _ ≤ c := integral_mono ((integrable_const _).sub (hDi.const_mul L)) hgi fun ω => by
          linarith [(abs_le.1 (hgD ω)).1]
  have hLC : L ≤ C := by
    have : 1 ≤ Real.exp (2 * L * K) := Real.one_le_exp (by positivity)
    nlinarith
  have hlog_up : Real.log (∫ ω, Real.exp (g (t ω)) ∂μ) ≤ g m + C * E := by
    have hpos : 0 < Real.exp (g m) * (1 + C * E) := by positivity
    have h1 := Real.log_le_log hSpos hint_up
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + C * E by positivity)
    linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hLC hE0]
  · linarith

/-- **Plugging the mean into a log-mean-exponential** (variance form, for a probability
measure). Under the assumptions of `abs_log_integral_exp_sub_le`,
`|log ∫ exp (g t) - g (∫ t)| ≤ L exp (2 L K) √Var[t]`. -/
theorem abs_log_integral_exp_sub_le_sqrt_variance (htm : Measurable t)
    (hgt : Measurable fun ω => g (t ω)) (hL : 0 ≤ L) (ht : ∀ ω, |t ω| ≤ K)
    (hg : ∀ a b, |a| ≤ K → |b| ≤ K → |g a - g b| ≤ L * |a - b|) :
    |Real.log (∫ ω, Real.exp (g (t ω)) ∂μ) - g (∫ ω, t ω ∂μ)| ≤
      L * Real.exp (2 * L * K) * Real.sqrt (Var[t; μ]) := by
  refine (abs_log_integral_exp_sub_le htm hgt hL ht hg).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : Nonempty Ω := μ.nonempty_of_neZero
  have hti : MemLp t 2 μ := MemLp.of_bound htm.aestronglyMeasurable K
    (ae_of_all _ fun ω => by simpa using ht ω)
  set m : ℝ := ∫ ω, t ω ∂μ with hm
  have hDm : MemLp (fun ω => |t ω - m|) 2 μ := (hti.sub (memLp_const m)).abs
  have h1 := variance_nonneg (fun ω => |t ω - m|) μ
  rw [variance_eq_sub hDm] at h1
  have hvar : Var[t; μ] = ∫ ω, |t ω - m| ^ 2 ∂μ := by
    simp_rw [sq_abs]
    exact variance_eq_integral hti.aemeasurable
  refine Real.le_sqrt_of_sq_le ?_
  rw [hvar]
  simpa using h1

end Measure

section Finite

private lemma isProbabilityMeasure_count_withDensity_ofReal [MeasurableSpace α]
    [MeasurableSingletonClass α] (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    IsProbabilityMeasure (Measure.count.withDensity fun x => ENNReal.ofReal (p x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hp0 x, hp1, ENNReal.ofReal_one]

/-- Integration against the weighted counting measure `∑ x, p x δ_x` on a finite type is the
weighted sum (`MeasureTheory.integral_count_withDensity_ofReal` for a finite type). -/
private lemma integral_count_withDensity_ofReal' [MeasurableSpace α] [MeasurableSingletonClass α]
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (f : α → ℝ) :
    ∫ x, f x ∂(Measure.count.withDensity fun x => ENNReal.ofReal (p x)) = ∑ x, p x * f x := by
  have := isProbabilityMeasure_count_withDensity_ofReal hp0 hp1
  rw [integral_count_withDensity_ofReal hp0 (Integrable.of_finite), tsum_fintype]
  simp only [smul_eq_mul]

/-- **Plugging the mean into a log-mean-exponential** (mean absolute deviation form). If `p` is a
probability vector, `|t| ≤ K`, and `g` is `L`-Lipschitz on `[-K, K]`, then
`|log ∑ p exp (g t) - g (∑ p t)| ≤ L exp (2 L K) ∑ p |t - ∑ p t|`. -/
theorem abs_log_sum_mul_exp_sub_le (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hL : 0 ≤ L)
    (ht : ∀ x, |t x| ≤ K)
    (hg : ∀ a b, |a| ≤ K → |b| ≤ K → |g a - g b| ≤ L * |a - b|) :
    |Real.log (∑ x, p x * Real.exp (g (t x))) - g (∑ x, p x * t x)| ≤
      L * Real.exp (2 * L * K) * ∑ x, p x * |t x - ∑ y, p y * t y| := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_count_withDensity_ofReal hp0 hp1
  have h := abs_log_integral_exp_sub_le (μ := Measure.count.withDensity fun x => ENNReal.ofReal
    (p x)) (t := t) (g := g) (measurable_of_finite _) (measurable_of_finite _) hL ht hg
  simpa only [integral_count_withDensity_ofReal' hp0 hp1] using h

/-- **Plugging the mean into a log-mean-exponential** (variance form). Under the assumptions of
`abs_log_sum_mul_exp_sub_le`,
`|log ∑ p exp (g t) - g (∑ p t)| ≤ L exp (2 L K) √(∑ p t² - (∑ p t)²)`. -/
theorem abs_log_sum_mul_exp_sub_le_sqrt (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hL : 0 ≤ L)
    (ht : ∀ x, |t x| ≤ K)
    (hg : ∀ a b, |a| ≤ K → |b| ≤ K → |g a - g b| ≤ L * |a - b|) :
    |Real.log (∑ x, p x * Real.exp (g (t x))) - g (∑ x, p x * t x)| ≤
      L * Real.exp (2 * L * K) *
        Real.sqrt (∑ x, p x * t x ^ 2 - (∑ x, p x * t x) ^ 2) := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_count_withDensity_ofReal hp0 hp1
  have h := abs_log_integral_exp_sub_le_sqrt_variance
    (μ := Measure.count.withDensity fun x => ENNReal.ofReal (p x)) (t := t) (g := g)
    (measurable_of_finite _) (measurable_of_finite _) hL ht hg
  have hmem : MemLp t 2 (Measure.count.withDensity fun x => ENNReal.ofReal (p x)) :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable K
      (ae_of_all _ fun ω => by simpa using ht ω)
  rw [variance_eq_sub hmem] at h
  simpa only [Pi.pow_apply, integral_count_withDensity_ofReal' hp0 hp1] using h

end Finite

end Gibbs
