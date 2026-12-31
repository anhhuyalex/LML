/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# A centred random field does not decrease the mean free energy

Let `e` be a fixed energy and let `a ω` be a random energy, independent of `e`, with mean zero at
every point. Then `log ∫ exp e dμ ≤ 𝔼 log ∫ exp (e + a ω) dμ`. By Jensen's inequality for the
Gibbs measure of `e`, the logarithm grows at least by the Gibbs average of `a ω`, and this average
has mean zero. No bound for the size of the field is needed: the Gibbs measure is that of `e` and
does not depend on the field. Neither the reference measure nor the law of the field has to be
Gaussian. The finite version for Gaussian fields, with an upper bound, is
`ProbabilityTheory.integral_log_sum_exp_prod_add_mem_Icc`.

## Main statements

* `MeasureTheory.log_integral_exp_add_integral_le_integral_log_integral_exp_add`: the inequality
  with the mean of the Gibbs average of the field.
* `MeasureTheory.log_integral_exp_le_integral_log_integral_exp_add`: the case of a centred field.
-/

public section

namespace MeasureTheory

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure α} [NeZero μ]
  {P : Measure Ω} [IsProbabilityMeasure P] {e : α → ℝ} {a : Ω → α → ℝ}

/-- **A random energy raises the mean free energy at least by its mean Gibbs average**, taken
under the Gibbs measure without the random energy. -/
theorem log_integral_exp_add_integral_le_integral_log_integral_exp_add
    (he : Integrable (fun x => Real.exp (e x)) μ)
    (hea : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e x + a ω x)) μ)
    (ha : ∀ᵐ ω ∂P, Integrable (a ω) (μ.tilted e))
    (hai : Integrable (fun ω => ∫ x, a ω x ∂μ.tilted e) P)
    (hlog : Integrable (fun ω => Real.log (∫ x, Real.exp (e x + a ω x) ∂μ)) P) :
    Real.log (∫ x, Real.exp (e x) ∂μ) + ∫ ω, ∫ x, a ω x ∂μ.tilted e ∂P ≤
      ∫ ω, Real.log (∫ x, Real.exp (e x + a ω x) ∂μ) ∂P := by
  have h : ∫ ω, ∫ x, a ω x ∂μ.tilted e ∂P ≤ ∫ ω, (Real.log (∫ x, Real.exp (e x + a ω x) ∂μ) -
      Real.log (∫ x, Real.exp (e x) ∂μ)) ∂P := by
    refine integral_mono_ae hai (hlog.sub (integrable_const _)) ?_
    filter_upwards [hea, ha] with ω h₁ h₂
    exact integral_tilted_le_log_integral_exp_add_sub_log_integral_exp he h₁ h₂
  rw [integral_sub hlog (integrable_const _), integral_const, probReal_univ, one_smul] at h
  linarith only [h]

/-- **A centred random field does not decrease the mean free energy.** -/
theorem log_integral_exp_le_integral_log_integral_exp_add
    (he : Integrable (fun x => Real.exp (e x)) μ)
    (hea : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e x + a ω x)) μ)
    (ha : Integrable (Function.uncurry a) (P.prod (μ.tilted e)))
    (ha0 : ∀ᵐ x ∂μ.tilted e, ∫ ω, a ω x ∂P = 0)
    (hlog : Integrable (fun ω => Real.log (∫ x, Real.exp (e x + a ω x) ∂μ)) P) :
    Real.log (∫ x, Real.exp (e x) ∂μ) ≤
      ∫ ω, Real.log (∫ x, Real.exp (e x + a ω x) ∂μ) ∂P := by
  have : IsProbabilityMeasure (μ.tilted e) := isProbabilityMeasure_tilted he
  have h := log_integral_exp_add_integral_le_integral_log_integral_exp_add he hea
    ha.prod_right_ae ha.integral_prod_left hlog
  rwa [integral_integral_swap ha, integral_congr_ae ha0, integral_zero, add_zero] at h

end MeasureTheory
