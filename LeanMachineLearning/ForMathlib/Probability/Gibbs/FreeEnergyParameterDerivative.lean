/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The mean free energy as a function of several parameters

Let a finite system have the random energy `∑ₖ cₖ X k` with finitely many observables `X k` and real
parameters `cₖ`. The mean free energy is differentiable along every curve of parameters, and its
partial derivatives are the mean Gibbs averages of the observables. The inverse temperature
(`MeasureTheory.hasDerivAt_integral_log_sum_exp`) is the case of one parameter.

## Main results

* `MeasureTheory.integrable_integral_count_tilted_of_integrable`: the Gibbs average of an integrable
  observable is integrable.
* `MeasureTheory.integral_integral_sq_sub_count_tilted_le`: the mean square distance of a bounded
  observable to a number is at most a constant times the mean distance.
* `MeasureTheory.hasDerivAt_integral_log_sum_exp_sum_mul`: the derivative along a curve.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace MeasureTheory

variable {α Ω κ : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Gibbs average of an integrable random observable of a finite system is integrable. The
energies are arbitrary measurable functions. -/
theorem integrable_integral_count_tilted_of_integrable [Finite α] {E Y : Ω → α → ℝ}
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) (hY : ∀ a, Integrable (fun ω => Y ω a) μ) :
    Integrable (fun ω => ∫ a, Y ω a ∂(Measure.count.tilted (E ω))) μ := by
  have := Fintype.ofFinite α
  simp_rw [integral_count_tilted_smul]
  refine integrable_finsetSum _ fun a _ => ?_
  refine (hY a).bdd_mul (c := 1) (((hE a).exp).div
    (Finset.aemeasurable_fun_sum _ fun c _ => (hE c).exp)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have h1 : 0 ≤ ∑ c, Real.exp (E ω c) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le h1)]
  exact div_le_one_of_le₀ (Finset.single_le_sum (f := fun c => Real.exp (E ω c))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)) h1

/-- The mean square distance to `m` of an observable with values in `[-1, 1]` is at most `1 + |m|`
times its mean distance to `m`, for a random Gibbs measure on a finite set. -/
theorem integral_integral_sq_sub_count_tilted_le [Finite α] [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) {R : α → ℝ} (hR : ∀ a, |R a| ≤ 1)
    (m : ℝ) : ∫ ω, ∫ a, (R a - m) ^ 2 ∂(Measure.count.tilted (E ω)) ∂μ ≤
      (1 + |m|) * ∫ ω, ∫ a, |R a - m| ∂(Measure.count.tilted (E ω)) ∂μ := by
  have h1 : Integrable (fun ω => ∫ a, |R a - m| ∂(Measure.count.tilted (E ω))) μ :=
    integrable_integral_count_tilted_of_integrable hE fun a => integrable_const |R a - m|
  have h2 (ω : Ω) : ∫ a, (R a - m) ^ 2 ∂(Measure.count.tilted (E ω)) ≤
      (1 + |m|) * ∫ a, |R a - m| ∂(Measure.count.tilted (E ω)) := by
    rw [← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun a => ?_
    simp only
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add_left (hR a) _)) (abs_nonneg _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun a => sq_nonneg (R a - m))
    (h1.const_mul _) (.of_forall h2)

/-- The mean distance of a random observable to its mean is at most twice its mean distance to any
number `c`, for a random Gibbs measure on a finite set. -/
theorem integral_integral_abs_sub_integral_count_tilted_le [Finite α] [IsProbabilityMeasure μ]
    {E Y : Ω → α → ℝ} (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ)
    (hY : ∀ a, Integrable (fun ω => Y ω a) μ) (c : ℝ) :
    ∫ ω, ∫ a, |Y ω a - ∫ ω', ∫ a', Y ω' a' ∂(Measure.count.tilted (E ω')) ∂μ|
      ∂(Measure.count.tilted (E ω)) ∂μ ≤
        2 * ∫ ω, ∫ a, |Y ω a - c| ∂(Measure.count.tilted (E ω)) ∂μ := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [integral_of_isEmpty]
  have (ω : Ω) : IsProbabilityMeasure (Measure.count.tilted (E ω)) :=
    isProbabilityMeasure_tilted .of_finite
  set m := ∫ ω, ∫ a, Y ω a ∂(Measure.count.tilted (E ω)) ∂μ
  have hi : Integrable (fun ω => ∫ a, |Y ω a - c| ∂(Measure.count.tilted (E ω))) μ :=
    integrable_integral_count_tilted_of_integrable hE fun a =>
      ((hY a).sub (integrable_const c)).abs
  have hm : |c - m| ≤ ∫ ω, ∫ a, |Y ω a - c| ∂(Measure.count.tilted (E ω)) ∂μ := by
    have h : m - c = ∫ ω, ∫ a, (Y ω a - c) ∂(Measure.count.tilted (E ω)) ∂μ := by
      simp_rw [integral_sub Integrable.of_finite (integrable_const c)]
      rw [integral_sub (integrable_integral_count_tilted_of_integrable hE hY) (by simp)]
      simp [m]
    rw [abs_sub_comm, h]
    exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) hi (.of_forall fun _ => abs_integral_le_integral_abs))
  calc ∫ ω, ∫ a, |Y ω a - m| ∂(Measure.count.tilted (E ω)) ∂μ
      ≤ ∫ ω, (∫ a, |Y ω a - c| ∂(Measure.count.tilted (E ω)) + |c - m|) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
          (hi.add (integrable_const _)) (.of_forall fun ω => ?_)
        refine (integral_mono (g := fun a => |Y ω a - c| + |c - m|) .of_finite .of_finite
          fun a => abs_sub_le _ _ _).trans_eq ?_
        rw [integral_add .of_finite (integrable_const _)]
        simp
    _ ≤ 2 * ∫ ω, ∫ a, |Y ω a - c| ∂(Measure.count.tilted (E ω)) ∂μ := by
        rw [integral_add hi (integrable_const _)]
        simpa [two_mul] using hm

/-- **The mean free energy along a curve of parameters.** Let `X k`, `k ∈ κ`, be finitely many
random observables of a finite system with integrable values, and let the parameters `c r k` be
continuously differentiable in `r` near `t`. Then the mean free energy
`𝔼 log ∑ₐ exp (∑ₖ c r k X k a)` has the derivative `∑ₖ c' t k 𝔼 ⟨X k⟩` at `t`. So the mean free
energy is a differentiable function of the parameters, and its partial derivatives are the mean
Gibbs averages of the observables. -/
theorem hasDerivAt_integral_log_sum_exp_sum_mul [Fintype α] [Nonempty α] [IsFiniteMeasure μ]
    [Fintype κ]
    {X : κ → Ω → α → ℝ} (hX : ∀ k a, Integrable (fun ω => X k ω a) μ) {c c' : ℝ → κ → ℝ} {t : ℝ}
    (hc : ∀ k, ∀ᶠ r in 𝓝 t, HasDerivAt (fun r => c r k) (c' r k) r)
    (hc' : ∀ k, ContinuousAt (fun r => c' r k) t) :
    HasDerivAt (fun r => ∫ ω, Real.log (∑ a, Real.exp (∑ k, c r k * X k ω a)) ∂μ)
      (∑ k, c' t k * ∫ ω, ∫ a, X k ω a ∂(Measure.count.tilted fun a => ∑ k, c t k * X k ω a) ∂μ)
      t := by
  have hi (d : κ → ℝ) (a : α) : Integrable (fun ω => ∑ k, d k * X k ω a) μ :=
    integrable_finsetSum _ fun k _ => (hX k a).const_mul _
  -- the derivatives are bounded near `t`
  obtain ⟨S, hS, hSb⟩ : ∃ S ∈ 𝓝 t, ∀ r ∈ S, ∀ k,
      HasDerivAt (fun r => c r k) (c' r k) r ∧ |c' r k| ≤ |c' t k| + 1 :=
    Filter.eventually_iff_exists_mem.1 <| eventually_all.2 fun k =>
      (hc k).and ((hc' k).abs.eventually_le_const (lt_add_one _))
  have key := hasDerivAt_integral_log_sum_exp_path (μ := μ) (t := t)
    (f := fun r ω a => ∑ k, c r k * X k ω a) (f' := fun r ω a => ∑ k, c' r k * X k ω a)
    (B := fun ω => ∑ a, ∑ k, (|c' t k| + 1) * |X k ω a|) hS (fun r a => (hi _ a).aemeasurable)
    (integrable_log_sum_exp (hi _))
    (fun ω r hr a => HasDerivAt.fun_sum fun k _ => (hSb r hr k).1.mul_const _)
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun k _ =>
      (hX k a).abs.const_mul _) fun ω r hr a => by
        refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ k, (|c' t k| + 1) * |X k ω a|)
          (fun a _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ a))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hSb r hr k).2 (abs_nonneg _)
  refine key.congr_deriv ?_
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => integrable_integral_count_tilted_of_integrable
    (fun a => (hi _ a).aemeasurable) fun a => (hX k a).const_mul _]
  exact integral_congr_ae (ae_of_all _ fun ω => integral_finsetSum _ fun k _ => .of_finite)

end MeasureTheory
