/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative of a Gaussian average in the variance

For `f` integrable against a centred Gaussian of variance `q' > q > 0`, the average
`v ↦ E f (N(0, v))` is differentiable at `q`, with derivative
`E [((Z² - q) / (2 q²)) f(Z)]` for `Z ~ N(0, q)`. No regularity of `f` is used: it is the Gaussian
density that is differentiated. For smooth `f`, two integrations by parts turn the right hand side
into `E f''(Z) / 2`, the heat equation.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_gaussianReal_variance`
-/

public section

open MeasureTheory Set
open scoped NNReal Real Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the centred Gaussian density in its variance. -/
private lemma hasDerivAt_gaussianPDFReal_variance {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun w : ℝ => gaussianPDFReal 0 w.toNNReal x)
      (gaussianPDFReal 0 v.toNNReal x * ((x ^ 2 - v) / (2 * v ^ 2))) v := by
  have heq : (fun w : ℝ => gaussianPDFReal 0 w.toNNReal x)
      =ᶠ[𝓝 v] fun w => (√(2 * π * w))⁻¹ * Real.exp (-x ^ 2 / (2 * w)) := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    simp [gaussianPDFReal, Real.coe_toNNReal w (le_of_lt hw)]
  have h1 : HasDerivAt (fun w : ℝ => √(2 * π * w)) (2 * π / (2 * √(2 * π * v))) v := by
    have h := ((hasDerivAt_id v).const_mul (2 * π)).sqrt (by simp [Real.pi_ne_zero, hv.ne'])
    simpa using h
  have h2 : HasDerivAt (fun w : ℝ => -x ^ 2 / (2 * w)) (x ^ 2 / (2 * v ^ 2)) v := by
    have h := (hasDerivAt_const v (-x ^ 2)).fun_div ((hasDerivAt_id v).const_mul 2)
      (by simp [hv.ne'])
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hs : √(2 * π * v) ≠ 0 := by positivity
  refine (((h1.fun_inv hs).mul h2.exp).congr_of_eventuallyEq heq).congr_deriv ?_
  have h0 := heq.self_of_nhds
  simp only at h0
  rw [h0]
  have hsq : √(2 * π * v) ^ 2 = 2 * π * v := Real.sq_sqrt (by positivity)
  field_simp
  rw [hsq]
  ring

/-- A uniform bound on the derivative of the density for variances in `(q / 2, q₁)` by the density
at a larger variance `q'`. -/
private lemma abs_gaussianPDFReal_mul_le {q q₁ q' v : ℝ} (hq : 0 < q) (hqq : q < q₁)
    (h1 : q₁ < q') (hv : v ∈ Ioo (q / 2) q₁) (x : ℝ) :
    |gaussianPDFReal 0 v.toNNReal x * ((x ^ 2 - v) / (2 * v ^ 2))|
      ≤ 2 * √(2 * π * q') * (1 / (1 / (2 * q₁) - 1 / (2 * q')) + q₁) / (√(π * q) * q ^ 2)
        * gaussianPDFReal 0 q'.toNNReal x := by
  have hv0 : 0 < v := lt_trans (by positivity) hv.1
  have hq1 : 0 < q₁ := hq.trans hqq
  have hq' : 0 < q' := hq1.trans h1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (2 * q₁) - 1 / (2 * q') := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hp : gaussianPDFReal 0 v.toNNReal x
      ≤ (√(π * q))⁻¹ * Real.exp (-x ^ 2 / (2 * q₁)) := by
    simp only [gaussianPDFReal, Real.coe_toNNReal v hv0.le, sub_zero]
    refine mul_le_mul (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)) ?_
      (Real.exp_nonneg _) (by positivity)
    · nlinarith [Real.pi_pos, hv.1]
    · rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith [hv.2])
  have hr : |(x ^ 2 - v) / (2 * v ^ 2)| ≤ 2 * (x ^ 2 + q₁) / q ^ 2 := by
    rw [abs_div, abs_of_pos (show 0 < 2 * v ^ 2 by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : |x ^ 2 - v| ≤ x ^ 2 + q₁ :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith [hv.2, sq_nonneg x]⟩
    have hb : q ^ 2 ≤ 4 * v ^ 2 := by nlinarith [hv.1]
    nlinarith [mul_le_mul ha hb (sq_nonneg q) (by positivity)]
  have he : (x ^ 2 + q₁) * Real.exp (-x ^ 2 / (2 * q₁))
      ≤ (1 / δ + q₁) * Real.exp (-x ^ 2 / (2 * q')) := by
    have hsplit : -x ^ 2 / (2 * q₁) = -(δ * x ^ 2) + -x ^ 2 / (2 * q') := by
      rw [hδ]; ring
    rw [hsplit, Real.exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hx : x ^ 2 * Real.exp (-(δ * x ^ 2)) ≤ 1 / δ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hδ0, one_mul,
        mul_comm]
      linarith [Real.add_one_le_exp (δ * x ^ 2)]
    have h1' : Real.exp (-(δ * x ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left h1' hq1.le]
  have hpq : gaussianPDFReal 0 q'.toNNReal x
      = (√(2 * π * q'))⁻¹ * Real.exp (-x ^ 2 / (2 * q')) := by
    simp [gaussianPDFReal, Real.coe_toNNReal q' hq'.le]
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), hpq, ← hδ]
  calc _ ≤ ((√(π * q))⁻¹ * Real.exp (-x ^ 2 / (2 * q₁))) * (2 * (x ^ 2 + q₁) / q ^ 2) :=
        mul_le_mul hp hr (abs_nonneg _) (by positivity)
    _ = 2 / (√(π * q) * q ^ 2) * ((x ^ 2 + q₁) * Real.exp (-x ^ 2 / (2 * q₁))) := by ring
    _ ≤ 2 / (√(π * q) * q ^ 2) * ((1 / δ + q₁) * Real.exp (-x ^ 2 / (2 * q'))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
        have : √(2 * π * q') ≠ 0 := by positivity
        field_simp

/-- **The derivative of a Gaussian average in the variance.** It suffices that `f` be integrable
for some variance larger than `q`; no regularity of `f` is needed. -/
theorem hasDerivAt_integral_gaussianReal_variance {f : ℝ → E} {q q' : ℝ} (hq : 0 < q)
    (hqq : q < q') (hf : Integrable f (gaussianReal 0 q'.toNNReal)) :
    HasDerivAt (fun v : ℝ => ∫ x, f x ∂gaussianReal 0 v.toNNReal)
      (∫ x, ((x ^ 2 - q) / (2 * q ^ 2)) • f x ∂gaussianReal 0 q.toNNReal) q := by
  have hne : ∀ {v : ℝ}, 0 < v → v.toNNReal ≠ 0 := fun hv => (Real.toNNReal_pos.2 hv).ne'
  have hq' : 0 < q' := hq.trans hqq
  obtain ⟨q₁, h1, h2⟩ := exists_between hqq
  have hF : Integrable (fun x => gaussianPDFReal 0 q'.toNNReal x • f x) := by
    rw [gaussianReal_of_var_ne_zero _ (hne hq'),
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
    simpa only [toReal_gaussianPDF] using hf
  have hfm : AEStronglyMeasurable f volume := by
    have h := ((measurable_gaussianPDFReal 0 q'.toNNReal).inv.aestronglyMeasurable
      (μ := volume)).smul hF.aestronglyMeasurable
    refine h.congr (ae_of_all _ fun x => ?_)
    exact inv_smul_smul₀ (gaussianPDFReal_pos _ _ _ (hne hq')).ne' (f x)
  have hm : ∀ v : ℝ, AEStronglyMeasurable
      (fun x => gaussianPDFReal 0 v.toNNReal x • f x) volume := fun v =>
    (measurable_gaussianPDFReal _ _).aestronglyMeasurable.smul hfm
  have hint : Integrable (fun x => gaussianPDFReal 0 q.toNNReal x • f x) := by
    refine (hF.norm.const_mul (√(2 * π * q') / √(2 * π * q))).mono' (hm q) (ae_of_all _ fun x => ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hs : √(2 * π * q') ≠ 0 := by positivity
    simp only [gaussianPDFReal, Real.coe_toNNReal q hq.le, Real.coe_toNNReal q' hq'.le, sub_zero]
    rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hs, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun v x => gaussianPDFReal 0 v.toNNReal x • f x)
    (F' := fun v x => (gaussianPDFReal 0 v.toNNReal x * ((x ^ 2 - v) / (2 * v ^ 2))) • f x)
    (bound := fun x => 2 * √(2 * π * q') * (1 / (1 / (2 * q₁) - 1 / (2 * q')) + q₁)
      / (√(π * q) * q ^ 2) * ‖gaussianPDFReal 0 q'.toNNReal x • f x‖)
    (Ioo_mem_nhds (by linarith : q / 2 < q) h1) (.of_forall hm) hint
    (((measurable_gaussianPDFReal _ _).mul (by fun_prop)).aestronglyMeasurable.smul hfm)
    (ae_of_all _ fun x v hv => by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 q'.toNNReal x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_gaussianPDFReal_mul_le hq h1 h2 hv x) (norm_nonneg _))
    (hF.norm.const_mul _)
    (ae_of_all _ fun x v hv => (hasDerivAt_gaussianPDFReal_variance
      (lt_trans (by positivity) hv.1) x).smul_const (f x))).2
  refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hq] with v hv
    exact integral_gaussianReal_eq_integral_smul (hne hv)
  · rw [integral_gaussianReal_eq_integral_smul (hne hq)]
    exact integral_congr_ae (ae_of_all _ fun x => mul_smul _ _ _)

end ProbabilityTheory
