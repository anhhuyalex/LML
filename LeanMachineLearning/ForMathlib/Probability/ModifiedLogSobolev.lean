/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Modified logarithmic Sobolev inequalities

A modified logarithmic Sobolev inequality bounds the entropy of a positive function `f` by the
Dirichlet form of `log f` and `f`. This file contains the two basic examples.

* For the process which replaces its value by an independent sample at rate one, the Dirichlet form
  is the covariance. The inequality `Ent f ≤ Cov(log f, f)` holds for every probability measure. It
  is Jensen's inequality for the logarithm.
* For a diffusion, the Dirichlet form of `log f` and `f` is `∫ ‖∇f‖² / f`. The inequality is the
  logarithmic Sobolev inequality for the function `√f`.

## Main results

* `MeasureTheory.entropy_le_covariance_log`: `Ent f ≤ Cov(log f, f)`.
* `MeasureTheory.Measure.LogSobolevInequality.entropy_le_integral_sq_norm_fderiv_div`: if `μ`
  satisfies the logarithmic Sobolev inequality with constant `C`, then
  `Ent f ≤ C / 2 * ∫ ‖∇f‖² / f`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Examples 3.21 and 3.23.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ContDiff

namespace MeasureTheory

/-- **The discrete modified logarithmic Sobolev inequality.** Under any probability measure, the
entropy of a positive function `f` is at most the covariance of `log f` and `f`. -/
theorem entropy_le_covariance_log {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ᵐ x ∂μ, 0 < f x) (hi : Integrable f μ)
    (hlog : Integrable (fun x => log (f x)) μ) (hmul : Integrable (fun x => f x * log (f x)) μ) :
    μ.entropy f ≤ cov[fun x => log (f x), f; μ] := by
  have hm : 0 < ∫ x, f x ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae (hf.mono fun _ => le_of_lt) hi).2 ?_
    have h : Function.support f =ᵐ[μ] Set.univ :=
      Filter.eventuallyEqSet_univ.2 (hf.mono fun x h => h.ne')
    simp [measure_congr h]
  set m := ∫ x, f x ∂μ with hm_def
  have hjensen : ∫ x, log (f x) ∂μ ≤ log m := by
    have h : ∫ x, log (f x) ∂μ ≤ ∫ x, (f x / m + (log m - 1)) ∂μ := by
      refine integral_mono_ae hlog ((hi.div_const m).add (integrable_const _)) ?_
      refine hf.mono fun x h => ?_
      have := log_le_sub_one_of_pos (div_pos h hm)
      rw [log_div h.ne' hm.ne'] at this
      dsimp only
      linarith
    rw [integral_add (hi.div_const m) (integrable_const _), integral_div, ← hm_def,
      div_self hm.ne'] at h
    simpa using h
  have hcov : cov[fun x => log (f x), f; μ] =
      ∫ x, f x * log (f x) ∂μ - m * ∫ x, log (f x) ∂μ := by
    have h : ∀ x, (log (f x) - ∫ x, log (f x) ∂μ) * (f x - m) =
        f x * log (f x) - m * log (f x) - (∫ x, log (f x) ∂μ) * (f x - m) := fun x => by ring
    have h1 : Integrable (fun x => f x * log (f x) - m * log (f x)) μ :=
      hmul.sub (hlog.const_mul m)
    have h2 : Integrable (fun x => (∫ x, log (f x) ∂μ) * (f x - m)) μ :=
      (hi.sub (integrable_const m)).const_mul _
    rw [covariance, integral_congr_ae (.of_forall h), integral_sub h1 h2]
    simp [integral_sub hmul (hlog.const_mul m), integral_const_mul,
      integral_sub hi (integrable_const m), ← hm_def]
  rw [hcov, Measure.entropy_def, ← hm_def]
  gcongr

/-- **The modified form of the logarithmic Sobolev inequality.** If `μ` satisfies the logarithmic
Sobolev inequality with constant `C`, then `Ent f ≤ C / 2 * ∫ ‖∇f‖² / f` for every positive smooth
function `f`. -/
theorem Measure.LogSobolevInequality.entropy_le_integral_sq_norm_fderiv_div {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {C : ℝ} (h : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ x, 0 < f x) (hi : Integrable f μ) (hmul : Integrable (fun x => f x * log (f x)) μ)
    (hd : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2 / f x) μ) :
    μ.entropy f ≤ C / 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 / f x ∂μ := by
  have hsq (x : E) : √(f x) ^ 2 = f x := sq_sqrt (hpos x).le
  have hs : ContDiff ℝ ∞ fun x => √(f x) := hf.sqrt fun x => (hpos x).ne'
  have hderiv (x : E) : ‖fderiv ℝ (fun x => √(f x)) x‖ ^ 2 =
      1 / 4 * (‖fderiv ℝ f x‖ ^ 2 / f x) := by
    rw [fderiv_sqrt (hf.differentiable (by simp) x) (hpos x).ne', norm_smul]
    simp only [mul_pow, norm_eq_abs, sq_abs, div_pow, hsq]
    ring
  have hm : AEStronglyMeasurable (fun x => ‖fderiv ℝ (fun x => √(f x)) x‖) μ := by
    have e : (fun x => ‖fderiv ℝ (fun x => √(f x)) x‖) =
        fun x => √(1 / 4 * (‖fderiv ℝ f x‖ ^ 2 / f x)) :=
      funext fun x => by rw [← hderiv, sqrt_sq (norm_nonneg _)]
    rw [e]
    exact continuous_sqrt.comp_aestronglyMeasurable (hd.1.const_mul _)
  have hL : MemLp (fun x => ‖fderiv ℝ (fun x => √(f x)) x‖) 2 μ := by
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    simp only [hderiv]
    exact hd.const_mul _
  have key := (Measure.LogSobolevInequality_def μ C).1 h _ hs hL
    (by simpa only [hsq] using hi) (by simpa only [hsq] using hmul)
  simp only [hsq, hderiv, integral_const_mul] at key
  linarith

end MeasureTheory
