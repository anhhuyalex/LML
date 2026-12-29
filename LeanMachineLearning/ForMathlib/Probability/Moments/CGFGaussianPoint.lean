/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GaussianField
import TauCeti.Probability.Moments.Convex

/-!
# The cumulant generating function at a Gaussian point

The cumulant generating function `cgf X μ` is measurable. If `exp (x X + s² X² / 2)` is integrable,
then `cgf X μ (x + s G)` is integrable for a standard Gaussian variable `G`.

## Main results

* `ProbabilityTheory.measurable_cgf`: the cumulant generating function is measurable.
* `ProbabilityTheory.integrable_cgf_add_mul_gaussianReal`: it is integrable at a Gaussian point.
* `ProbabilityTheory.cgf_le_integral_cgf_add_mul_gaussianReal`,
  `ProbabilityTheory.integral_abs_cgf_add_mul_gaussianReal_le`: Jensen's inequality and a bound of
  the mean absolute value.
* `ProbabilityTheory.measurable_uncurry_cgf_kernel`,
  `ProbabilityTheory.integrable_uncurry_cgf_kernel_add_mul_gaussianReal`: the same for a random
  measure.
-/

public section

open MeasureTheory Function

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

/-- The reflection preserves the standard Gaussian law. -/
private theorem measurePreserving_neg_gaussianReal :
    MeasurePreserving (fun y : ℝ => -y) (gaussianReal 0 1) (gaussianReal 0 1) :=
  ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩

omit [SFinite μ] in
/-- Convexity between the points `x + s y` and `x - s y`. -/
private theorem two_mul_cgf_le_cgf_add_cgf (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2)) μ) (y : ℝ) :
    2 * cgf X μ x ≤ cgf X μ (x + s * y) + cgf X μ (x + s * -y) := by
  have hc := TauCeti.convexOn_cgf.2 (integrable_exp_add_mul_mul_of_sq hX hi y)
    (integrable_exp_add_mul_mul_of_sq hX hi (-y)) one_half_pos.le one_half_pos.le
    (add_halves (1 : ℝ))
  simp only [smul_eq_mul] at hc
  rw [show 1 / 2 * (x + s * y) + 1 / 2 * (x + s * -y) = x by ring] at hc
  linarith only [hc]

/-- **The cumulant generating function at a Gaussian point is integrable:** if
`exp (x X + s² X² / 2)` is integrable for a nonzero s-finite measure, then `cgf X μ (x + s G)` is
integrable for a standard Gaussian variable `G`. The upper bound is `t ≤ exp t`. The lower bound
comes from convexity: `2 cgf X μ x ≤ cgf X μ (x + s y) + cgf X μ (x - s y)`. -/
theorem integrable_cgf_add_mul_gaussianReal [NeZero μ] (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2)) μ) :
    Integrable (fun y => cgf X μ (x + s * y)) (gaussianReal 0 1) := by
  have hint := integrable_exp_cgf_add_mul_gaussianReal hX hi
  have hsm : AEStronglyMeasurable (fun y => cgf X μ (x + s * y)) (gaussianReal 0 1) :=
    ((measurable_cgf hX).comp (by fun_prop)).aestronglyMeasurable
  have hintn := measurePreserving_neg_gaussianReal.integrable_comp_of_integrable hint
  refine ((hint.add hintn).add (integrable_const (2 * |cgf X μ x|))).mono' hsm
    (.of_forall fun y => ?_)
  have hc := two_mul_cgf_le_cgf_add_cgf hX hi y
  simp only [Pi.add_apply, Function.comp_apply, Real.norm_eq_abs]
  have h1 := Real.add_one_le_exp (cgf X μ (x + s * y))
  have h2 := Real.add_one_le_exp (cgf X μ (x + s * -y))
  have h3 := Real.exp_pos (cgf X μ (x + s * y))
  have h4 := Real.exp_pos (cgf X μ (x + s * -y))
  have h5 := neg_abs_le (cgf X μ x)
  have h6 := abs_nonneg (cgf X μ x)
  exact abs_le.2 ⟨by linarith only [hc, h2, h3, h5], by linarith only [h1, h4, h6]⟩

/-- **Jensen's inequality at a Gaussian point:** `cgf X μ x ≤ 𝔼 cgf X μ (x + s G)` for a standard
Gaussian variable `G`, if `exp (x X + s² X² / 2)` is integrable for a nonzero s-finite measure. -/
theorem cgf_le_integral_cgf_add_mul_gaussianReal [NeZero μ] (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2)) μ) :
    cgf X μ x ≤ ∫ y, cgf X μ (x + s * y) ∂gaussianReal 0 1 := by
  have h := integrable_cgf_add_mul_gaussianReal hX hi
  have hneg := measurePreserving_neg_gaussianReal.integrable_comp_of_integrable h
  have e : ∫ y, cgf X μ (x + s * -y) ∂gaussianReal 0 1 =
      ∫ y, cgf X μ (x + s * y) ∂gaussianReal 0 1 :=
    measurePreserving_neg_gaussianReal.integral_comp (Homeomorph.neg ℝ).measurableEmbedding
      fun y => cgf X μ (x + s * y)
  have hle := integral_mono (integrable_const _) (h.add hneg) (two_mul_cgf_le_cgf_add_cgf hX hi)
  simp only [integral_const, probReal_univ, one_smul] at hle
  have ha := integral_add h hneg
  simp only [Function.comp_def] at ha hle
  simp only [Pi.add_apply] at hle
  linarith only [hle, ha, e]

/-- **The mean absolute value of the cumulant generating function at a Gaussian point** is at most
`2 log 2 + 2 |log ∫ exp (x X + s² X² / 2)| + |cgf X μ x|`, if the integral is finite and the measure
is nonzero and s-finite. -/
theorem integral_abs_cgf_add_mul_gaussianReal_le [NeZero μ] (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2)) μ) :
    ∫ y, |cgf X μ (x + s * y)| ∂gaussianReal 0 1 ≤
      2 * Real.log 2 + 2 * |Real.log (∫ ω, Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2) ∂μ)| +
        |cgf X μ x| := by
  have h := integrable_cgf_add_mul_gaussianReal hX hi
  have he := integrable_exp_cgf_add_mul_gaussianReal hX hi
  have hp := mul_integral_max_zero_le_log_two_add_max_cgf (X := fun y => cgf X μ (x + s * y))
    (μ := gaussianReal 0 1) (t := 1) zero_le_one (by simpa only [one_mul] using he)
  have e : cgf (fun y => cgf X μ (x + s * y)) (gaussianReal 0 1) 1 =
      Real.log (∫ ω, Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2) ∂μ) := by
    simp only [cgf, mgf, one_mul]
    exact congrArg Real.log (integral_exp_cgf_add_mul_gaussianReal hX hi)
  rw [e, one_mul] at hp
  have ha : ∫ y, |cgf X μ (x + s * y)| ∂gaussianReal 0 1 =
      2 * ∫ y, max (cgf X μ (x + s * y)) 0 ∂gaussianReal 0 1 -
        ∫ y, cgf X μ (x + s * y) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul, ← integral_sub (h.pos_part.const_mul 2) h]
    refine integral_congr_ae (.of_forall fun y => ?_)
    rcases le_total 0 (cgf X μ (x + s * y)) with h0 | h0
    · simp only [abs_of_nonneg h0, max_eq_left h0]
      ring
    · simp only [abs_of_nonpos h0, max_eq_right h0]
      ring
  have hJ := cgf_le_integral_cgf_add_mul_gaussianReal hX hi
  have hm := max_le (le_abs_self (Real.log (∫ ω, Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2) ∂μ)))
    (abs_nonneg _)
  linarith only [ha, hp, hm, hJ, neg_abs_le (cgf X μ x)]

/-! ### Random measures -/

section Kernel

variable {Θ : Type*} [MeasurableSpace Θ] {κ : Kernel Θ Ω} [IsSFiniteKernel κ] {X : Θ → Ω → ℝ}

/-- The cumulant generating function of a family of variables under a random measure is jointly
measurable in the parameter and the argument. -/
theorem measurable_uncurry_cgf_kernel (hX : Measurable (uncurry X)) :
    Measurable (uncurry fun θ t => cgf (X θ) (κ θ) t) := by
  refine (StronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
    (f := fun p : (Θ × ℝ) × Ω => Real.exp (p.1.2 * X p.1.1 p.2)) ?_).measurable.log
  have h : Measurable fun p : (Θ × ℝ) × Ω => X p.1.1 p.2 :=
    hX.comp (by fun_prop : Measurable fun p : (Θ × ℝ) × Ω => (p.1.1, p.2))
  exact (by fun_prop :
    Measurable fun p : (Θ × ℝ) × Ω => Real.exp (p.1.2 * X p.1.1 p.2)).stronglyMeasurable

/-- **The cumulant generating function under a random measure at a Gaussian point is integrable.**
Let `κ θ ≠ 0` be a random measure whose parameter has the finite law `ν`, let `X θ` be a jointly
measurable family of variables, and let the center `h θ` be measurable. If
`exp (h θ X θ + s² (X θ)² / 2)` is `κ θ`-integrable for almost every `θ`, and the logarithm of its
integral and the value `cgf (X θ) (κ θ) (h θ)` are integrable over `θ`, then
`cgf (X θ) (κ θ) (h θ + s G)` is integrable over `θ` and an independent standard Gaussian variable
`G`. -/
theorem integrable_uncurry_cgf_kernel_add_mul_gaussianReal {ν : Measure Θ} [IsFiniteMeasure ν]
    [∀ θ, NeZero (κ θ)] (hX : Measurable (uncurry X)) {h : Θ → ℝ} (hh : Measurable h)
    (hi : ∀ᵐ θ ∂ν, Integrable (fun ω => Real.exp (h θ * X θ ω + s ^ 2 / 2 * X θ ω ^ 2)) (κ θ))
    (hl : Integrable
      (fun θ => Real.log (∫ ω, Real.exp (h θ * X θ ω + s ^ 2 / 2 * X θ ω ^ 2) ∂κ θ)) ν)
    (hc : Integrable (fun θ => cgf (X θ) (κ θ) (h θ)) ν) :
    Integrable (uncurry fun θ y => cgf (X θ) (κ θ) (h θ + s * y)) (ν.prod (gaussianReal 0 1)) := by
  have hsm : StronglyMeasurable (uncurry fun θ y => cgf (X θ) (κ θ) (h θ + s * y)) :=
    ((measurable_uncurry_cgf_kernel hX).comp
      (by fun_prop : Measurable fun p : Θ × ℝ => (p.1, h p.1 + s * p.2))).stronglyMeasurable
  refine (integrable_prod_iff hsm.aestronglyMeasurable).2 ⟨hi.mono fun θ h =>
    integrable_cgf_add_mul_gaussianReal hX.of_uncurry_left.aemeasurable h, ?_⟩
  refine (((integrable_const (2 * Real.log 2)).add (hl.abs.const_mul 2)).add hc.abs).mono'
    hsm.norm.integral_prod_right'.aestronglyMeasurable (hi.mono fun θ h => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact integral_abs_cgf_add_mul_gaussianReal_le hX.of_uncurry_left.aemeasurable h

end Kernel

end ProbabilityTheory
