/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Entropy.Duality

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
* `MeasureTheory.entropy_le_variance_div_integral`: `Ent f ≤ Var f / 𝔼 f`.
* `MeasureTheory.entropy_bool_le_integral_mul`, `MeasureTheory.entropy_bool_le_integral_sq_div`: the
  two inequalities for a Bernoulli variable.
* `MeasureTheory.Measure.LogSobolevInequality.entropy_le_integral_sq_norm_fderiv_div`: if `μ`
  satisfies the logarithmic Sobolev inequality with constant `C`, then
  `Ent f ≤ C / 2 * ∫ ‖∇f‖² / f`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Examples 3.21 and 3.23.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 6.18.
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

/-- **The entropy is at most the variance divided by the mean**, under any probability measure and
for every nonnegative square integrable function. If the mean is zero, both sides vanish. -/
theorem entropy_le_variance_div_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (h0 : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ) :
    μ.entropy f ≤ Var[f; μ] / ∫ x, f x ∂μ := by
  have hi : Integrable f μ := hf.integrable one_le_two
  have hc : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae h0
  rcases hc.eq_or_lt with hc | hc
  · have h : f =ᵐ[μ] fun _ => 0 := (integral_eq_zero_iff_of_nonneg_ae h0 hi).1 hc.symm
    rw [← hc, div_zero, Measure.entropy_congr_ae μ h, Measure.entropy_zero]
  have hlog : Integrable (fun x => f x * log (f x)) μ :=
    ((integrable_const 1).add hf.integrable_sq).mono'
      (continuous_mul_log.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun x => abs_mul_log_le_one_add_sq (f x))
  refine (Measure.entropy_le_integral_mul_log_sub μ hc.le hi hlog hc).trans ?_
  rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable, ← integral_div]
  refine integral_mono_of_nonneg (h0.mono fun x hx => ?_)
    ((hf.sub (memLp_const _)).integrable_sq.div_const _) (h0.mono fun x hx => ?_)
  · have := mul_log_sub_mul_log_ge hc hx
    simp only [Pi.zero_apply]
    linarith
  · have := TauCeti.mul_log_sub_mul_log_sub_le_sq_div hc hx
    dsimp only
    linarith

/-- The covariance under a probability measure with two atoms. -/
private theorem covariance_bool (ν : Measure Bool) [IsProbabilityMeasure ν] (f g : Bool → ℝ) :
    cov[f, g; ν] =
      ν.real {true} * ν.real {false} * ∫ x, (f (!x) - f x) * (g (!x) - g x) ∂ν := by
  have h : ν.real {false} = 1 - ν.real {true} := by
    rw [← probReal_compl_eq_one_sub (.singleton true)]
    congr
    ext x
    cases x <;> simp
  simp only [covariance, integral_fintype .of_finite, Fintype.sum_bool, smul_eq_mul, Bool.not_true,
    Bool.not_false, h]
  ring

/-- **The modified logarithmic Sobolev inequality for a Bernoulli variable** (Boucheron, Lugosi and
Massart, Lemma 6.18, first inequality): `Ent f ≤ p (1 - p) 𝔼 [∇f ∇(log f)]` with
`∇f x = f (1 - x) - f x`. -/
theorem entropy_bool_le_integral_mul (ν : Measure Bool) [IsProbabilityMeasure ν] {f : Bool → ℝ}
    (hf : ∀ x, 0 < f x) : ν.entropy f ≤ ν.real {true} * ν.real {false} *
      ∫ x, (f (!x) - f x) * (log (f (!x)) - log (f x)) ∂ν := by
  refine (entropy_le_covariance_log (.of_forall hf) .of_finite .of_finite .of_finite).trans_eq ?_
  rw [covariance_comm, covariance_bool]

/-- **The modified logarithmic Sobolev inequality for a Bernoulli variable** (Boucheron, Lugosi and
Massart, Lemma 6.18, second inequality): `Ent f ≤ p (1 - p) 𝔼 [(∇f)² / f]` with
`∇f x = f (1 - x) - f x`. -/
theorem entropy_bool_le_integral_sq_div (ν : Measure Bool) [IsProbabilityMeasure ν] {f : Bool → ℝ}
    (hf : ∀ x, 0 < f x) : ν.entropy f ≤ ν.real {true} * ν.real {false} *
      ∫ x, (f (!x) - f x) ^ 2 / f x ∂ν := by
  have h (x : Bool) : (f (!x) - f x) ^ 2 = (f true - f false) ^ 2 := by
    cases x
    · rfl
    · exact sub_sq_comm _ _
  have hJ := inv_integral_le_integral_inv (P := ν) (.of_forall hf) .of_finite
  refine (entropy_le_variance_div_integral (.of_forall fun x => (hf x).le) .of_discrete).trans ?_
  rw [← covariance_self .of_discrete, covariance_bool]
  simp only [← sq, h, div_eq_mul_inv, integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [mul_assoc]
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
