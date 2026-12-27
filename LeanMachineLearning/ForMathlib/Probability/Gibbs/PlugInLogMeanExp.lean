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
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedSecondOrder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# Plugging the mean into a log-mean-exponential

For a probability measure `μ`, a bounded observable `t` and a function `g` that is `L`-Lipschitz
on `[-K, K]`, the logarithm of the average of `exp (g t)` is close to `g` evaluated at the average
of `t`: `|log ∫ exp (g t) - g (∫ t)| ≤ L exp (2 L K) √(Var_μ t)`.  This is
`MeasureTheory.abs_log_integral_exp_le_exp_mul_integral_abs` for the energy `g t - g (∫ t)`, which
is at most `L |t - ∫ t| ≤ 2 L K` in absolute value.  The finite probability vectors of Gibbs
measures are the case of the weighted counting measure (`Measure.count.withDensity`).  This is the
step of Krzakala--Zdeborová, Exercise 2.2 (3), that turns the cavity formula into a statement about
the mean magnetization once the Gibbs variance is small.

* `abs_log_integral_exp_sub_le`, `abs_log_integral_exp_sub_le_sqrt_variance`: the bound for a
  probability measure, in terms of the mean absolute deviation and of the variance.
* `abs_log_sum_mul_exp_sub_le`, `abs_log_sum_mul_exp_sub_le_sqrt`: the same for a finite
  probability vector.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Gibbs

variable {α : Type*} [Fintype α] {p : α → ℝ} {t : α → ℝ} {g : ℝ → ℝ} {K L : ℝ}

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
  set m : ℝ := ∫ ω, t ω ∂μ with hm
  have hmK : |m| ≤ K := abs_integral_le_of_forall_abs_le μ ht
  have hD (ω : Ω) : |g (t ω) - g m| ≤ L * |t ω - m| := hg _ _ (ht ω) hmK
  have hb (ω : Ω) : |g (t ω) - g m| ≤ 2 * L * K :=
    (hD ω).trans ((mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (ht ω) hmK)) hL).trans_eq (by ring))
  have h := abs_log_integral_exp_le_exp_mul_integral_abs (μ := μ)
    (A := fun ω => g (t ω) - g m)
    (.of_bound (hgt.sub_const _).aestronglyMeasurable _ (ae_of_all _ hb))
    (mul_nonneg (mul_nonneg zero_le_two hL) ((abs_nonneg m).trans hmK))
    (ae_of_all _ fun ω => le_of_abs_le (hb ω))
  have hexp : Integrable (fun ω => Real.exp (g (t ω))) μ :=
    integrable_exp_of_ae_le (C := g m + 2 * L * K) hgt.aemeasurable
      (ae_of_all _ fun ω => by linarith [(abs_le.1 (hb ω)).2])
  simp only [Real.exp_sub] at h
  rw [integral_div, Real.log_div (integral_exp_pos hexp).ne' (Real.exp_pos _).ne',
    Real.log_exp] at h
  have hi : Integrable (fun ω => |t ω - m|) μ :=
    (Integrable.of_bound (htm.sub_const m).aestronglyMeasurable (K + K) (ae_of_all _ fun ω =>
      (abs_sub _ _).trans (add_le_add (ht ω) hmK))).abs
  have hle : ∫ ω, |g (t ω) - g m| ∂μ ≤ L * ∫ ω, |t ω - m| ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.const_mul L)
      (ae_of_all _ hD)
  exact h.trans ((mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq (by ring))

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
