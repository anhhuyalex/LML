/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GaussianField
import TauCeti.Probability.Moments.Convex

/-!
# The cumulant generating function at a Gaussian point

The cumulant generating function `cgf X μ` is measurable. If `exp (x X + s² X² / 2)` is integrable,
then `cgf X μ (x + s G)` is integrable for a standard Gaussian variable `G`.

## Main results

* `ProbabilityTheory.measurable_cgf`: the cumulant generating function is measurable.
* `ProbabilityTheory.integrable_cgf_add_mul_gaussianReal`: it is integrable at a Gaussian point.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {X : Ω → ℝ} {x s : ℝ}

/-- **The cumulant generating function is measurable**, for an almost everywhere measurable variable
`X` and an s-finite measure. No exponential moment has to be finite. -/
theorem measurable_cgf (hX : AEMeasurable X μ) : Measurable (cgf X μ) := by
  refine Real.measurable_log.comp ?_
  have e : mgf X μ = fun t => ∫ ω, Real.exp (t * hX.mk X ω) ∂μ := funext fun t =>
    integral_congr_ae (hX.ae_eq_mk.mono fun ω h => by simp only [h])
  rw [e]
  have := hX.measurable_mk
  exact (StronglyMeasurable.integral_prod_right
    (f := fun (t : ℝ) ω => Real.exp (t * hX.mk X ω)) (by fun_prop)).measurable

/-- **The cumulant generating function at a Gaussian point is integrable:** if
`exp (x X + s² X² / 2)` is integrable for a nonzero s-finite measure, then `cgf X μ (x + s G)` is
integrable for a standard Gaussian variable `G`. The upper bound is `t ≤ exp t`. The lower bound
comes from convexity: `2 cgf X μ x ≤ cgf X μ (x + s y) + cgf X μ (x - s y)`. -/
theorem integrable_cgf_add_mul_gaussianReal [NeZero μ] (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2)) μ) :
    Integrable (fun y => cgf X μ (x + s * y)) (gaussianReal 0 1) := by
  have hint := integrable_exp_cgf_add_mul_gaussianReal hX hi
  have hsm : AEStronglyMeasurable (fun y => cgf X μ (x + s * y)) (gaussianReal 0 1) := by
    simpa only [Function.comp_def, Real.log_exp] using
      (Real.measurable_log.comp_aemeasurable hint.aemeasurable).aestronglyMeasurable
  have hneg : MeasurePreserving (fun y : ℝ => -y) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hintn := hneg.integrable_comp_of_integrable hint
  refine ((hint.add hintn).add (integrable_const (2 * |cgf X μ x|))).mono' hsm
    (.of_forall fun y => ?_)
  have hc := TauCeti.convexOn_cgf.2 (integrable_exp_add_mul_mul_of_sq hX hi y)
    (integrable_exp_add_mul_mul_of_sq hX hi (-y)) one_half_pos.le one_half_pos.le
    (add_halves (1 : ℝ))
  simp only [smul_eq_mul] at hc
  rw [show 1 / 2 * (x + s * y) + 1 / 2 * (x + s * -y) = x by ring] at hc
  simp only [Pi.add_apply, Function.comp_apply, Real.norm_eq_abs]
  have h1 := Real.add_one_le_exp (cgf X μ (x + s * y))
  have h2 := Real.add_one_le_exp (cgf X μ (x + s * -y))
  have h3 := Real.exp_pos (cgf X μ (x + s * y))
  have h4 := Real.exp_pos (cgf X μ (x + s * -y))
  have h5 := neg_abs_le (cgf X μ x)
  have h6 := abs_nonneg (cgf X μ x)
  exact abs_le.2 ⟨by linarith only [hc, h2, h3, h5], by linarith only [h1, h4, h6]⟩

end ProbabilityTheory
