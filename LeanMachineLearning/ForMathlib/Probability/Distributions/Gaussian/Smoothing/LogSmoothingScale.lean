/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MixedPartialDeriv
public import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv

/-!
# Dependence of a smoothed log-likelihood on the scale

Let `f` be a measurable function with `|f x - f y| ≤ C (1 + |x - y|)` and let
`v s x = log 𝔼 exp f(x + s ξ)` for a standard Gaussian `ξ`. The average `𝔼 exp f(x + s ξ)` is the
Gauss–Weierstrass integral of `exp f` at time `s² / 2`, hence solves the heat equation. This gives
`∂ₛ v = s (∂ₓ² v + (∂ₓ v)²)`, and `∂ₓ v` is Lipschitz in the scale on every interval `[a, b]` with
`0 < a`, uniformly in `x` and `f`.

## Main results

* `ProbabilityTheory.integral_exp_comp_add_gaussianReal_eq_gaussWeierstrass`: the smoothed weight
  is a Gauss–Weierstrass integral.
* `ProbabilityTheory.hasDerivAt_deriv_log_integral_exp_comp_add_gaussianReal_scale`:
  `∂ₛ ∂ₓ v = s (∂ₓ³ v + 2 ∂ₓ v ∂ₓ² v)`.
* `ProbabilityTheory.exists_lipschitzOnWith_deriv_log_integral_exp_comp_add_gaussianReal`: `∂ₓ v` is
  Lipschitz in the scale, uniformly.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Chapter 3, for the smoothing
  `x ↦ log 𝔼 exp u(x + s ξ)`. The statements for functions of bounded oscillation are not taken
  from a source.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped NNReal ContDiff

namespace ProbabilityTheory

variable {f : ℝ → ℝ} {C s : ℝ}

/-- The measure with density `exp f`. -/
local notation "ν[" f "]" => volume.withDensity fun y => ENNReal.ofReal (Real.exp (f y))

/-- The logarithm of the smoothed weight at scale `s`. -/
local notation "v[" f ", " s "]" =>
  fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)

/-- **The smoothed weight is a Gauss–Weierstrass integral** at time `s² / 2`. -/
theorem integral_exp_comp_add_gaussianReal_eq_gaussWeierstrass (hf : Measurable f) (hs : s ≠ 0)
    (x : ℝ) : ∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1 =
      gaussWeierstrass ν[f] (s ^ 2 / 2) x := by
  set w : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s) with hw
  have hw0 : w ≠ 0 := fun h => pow_ne_zero 2 hs (congrArg NNReal.toReal h)
  have hmap : (gaussianReal 0 1).map (fun ξ => x + s * ξ) = gaussianReal x w := by
    rw [show (fun ξ => x + s * ξ) = (x + ·) ∘ (s * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    simp [hw]
  rw [← integral_map (φ := fun ξ => x + s * ξ) (f := fun y => Real.exp (f y)) (by fun_prop)
    (by fun_prop), hmap, integral_gaussianReal_eq_integral_smul hw0, gaussWeierstrass_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 : heatKernel (s ^ 2 / 2) (x - y) = gaussianPDFReal x w y := by
    have hws : (w : ℝ) = s ^ 2 := rfl
    have e1 : 4 * Real.pi * (s ^ 2 / 2) = 2 * Real.pi * (w : ℝ) := by rw [hws]; ring
    have e2 : -(x - y) ^ 2 / (4 * (s ^ 2 / 2)) = -(y - x) ^ 2 / (2 * (w : ℝ)) := by rw [hws]; ring
    rw [heatKernel_apply, gaussianPDFReal, Module.finrank_self, Nat.cast_one, neg_div,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs, e1, e2]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, h1, mul_comm]

/-- A weight of bounded oscillation is integrable against every Gaussian factor. -/
private theorem integrable_exp_neg_mul_sq_withDensity (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y => Real.exp (-c * ‖y‖ ^ 2)) ν[f] := by
  set w : ℝ≥0 := (2 * c.toNNReal)⁻¹ with hw
  have hw0 : w ≠ 0 := by simp [hw, hc]
  have hwc : (w : ℝ) = (2 * c)⁻¹ := by simp [hw, hc.le]
  have h1 := integrable_exp_mul_abs_gaussianReal (m := 0) (v := w) C
  rw [gaussianReal_of_var_ne_zero _ hw0,
    show gaussianPDF 0 w = fun y => ENNReal.ofReal (gaussianPDFReal 0 w y) from rfl,
    integrable_withDensity_iff (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hK : (0 : ℝ) < (√(2 * Real.pi * w))⁻¹ := by
    have : (0 : ℝ) < w := by rw [hwc]; positivity
    positivity
  refine (h1.const_mul (Real.exp (f 0 + C) / (√(2 * Real.pi * w))⁻¹)).mono' (by fun_prop)
    (ae_of_all _ fun y => ?_)
  have h2 := le_of_abs_le (hC y 0)
  rw [sub_zero] at h2
  have h3 : -(y - 0) ^ 2 / (2 * (w : ℝ)) = -c * y ^ 2 := by
    rw [hwc]
    field_simp
    ring
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal, h3,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
  calc Real.exp (-c * y ^ 2) * Real.exp (f y)
      ≤ Real.exp (-c * y ^ 2) * (Real.exp (f 0 + C) * Real.exp (C * |y|)) := by
        rw [← Real.exp_add (f 0 + C)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    _ = _ := by field_simp

/-- The Gauss–Weierstrass integral of `exp f` is positive at positive times. -/
private theorem gaussWeierstrass_exp_pos (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < gaussWeierstrass ν[f] t x := by
  have hs : √(2 * t) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have e : √(2 * t) ^ 2 / 2 = t := by rw [Real.sq_sqrt (by positivity)]; ring
  have h1 := integral_exp_comp_add_gaussianReal_eq_gaussWeierstrass hf hs x
  rw [e] at h1
  rw [← h1]
  refine integral_exp_pos ?_
  have h2 := integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (C * |√(2 * t)|)
  refine (h2.const_mul (Real.exp (f x + C))).mono'
    (Real.measurable_exp.comp (hf.comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  have h3 := le_of_abs_le (hC (x + √(2 * t) * ξ) x)
  rw [add_sub_cancel_left, abs_mul] at h3
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- Around every positive time there is a Gaussian factor for which the heat-equation theory of the
Gauss–Weierstrass integral applies to `exp f`. -/
private theorem exists_integrable_exp_neg_mul_sq (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 4 * c * t < 1 ∧ Integrable (fun y => Real.exp (-c * y ^ 2)) ν[f] := by
  have hc : 0 < (8 * t)⁻¹ := by positivity
  refine ⟨(8 * t)⁻¹, ?_, (integrable_exp_neg_mul_sq_withDensity hf hC hc).congr
    (ae_of_all _ fun y => by simp only [Real.norm_eq_abs, sq_abs])⟩
  rw [show 4 * (8 * t)⁻¹ * t = 1 / 2 by field_simp; ring]
  norm_num

/-- The logarithm of the Gauss–Weierstrass integral of `exp f` is smooth in time and space. -/
private theorem contDiffAt_log_gaussWeierstrass (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.log (gaussWeierstrass ν[f] p.1 p.2)) (t, x) := by
  obtain ⟨c, h4, hν⟩ := exists_integrable_exp_neg_mul_sq hf hC ht
  exact ((contDiffOn_gaussWeierstrass hν).contDiffAt
    (isOpen_setOf_fst_pos_and_mul_fst_lt_one.mem_nhds (x := (t, x)) ⟨ht, h4⟩)).log
    (gaussWeierstrass_exp_pos hf hC ht x).ne'

/-- The heat equation for the logarithm `V` of the Gauss–Weierstrass integral:
`∂ₜ V = ∂ₓ² V + (∂ₓ V)²`. -/
private theorem hasDerivAt_log_gaussWeierstrass (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let V := fun y => Real.log (gaussWeierstrass ν[f] t y)
    HasDerivAt (fun r => Real.log (gaussWeierstrass ν[f] r x))
      (iteratedDeriv 2 V x + deriv V x ^ 2) t := by
  intro V
  obtain ⟨c, h4, hν⟩ := exists_integrable_exp_neg_mul_sq hf hC ht
  set U := gaussWeierstrass ν[f] t with hU
  have hUs : ContDiff ℝ ∞ U := contDiff_gaussWeierstrass hν ht h4
  have hU0 (y : ℝ) : U y ≠ 0 := (gaussWeierstrass_exp_pos hf hC ht y).ne'
  have hV : deriv V = fun y => deriv U y / U y := funext fun y =>
    ((hUs.differentiable (by simp) y).hasDerivAt.log (hU0 y)).deriv
  have hV2 : iteratedDeriv 2 V x = iteratedDeriv 2 U x / U x - (deriv U x / U x) ^ 2 := by
    have h1 := hasDerivAt_iteratedDeriv_div_self (W := U) (j := 1) (hU0 x)
      (hUs.differentiable (by simp) x)
      (hUs.differentiable_iteratedDeriv 1 (by exact_mod_cast WithTop.coe_lt_top _) x)
    simp only [iteratedDeriv_one] at h1
    rw [iteratedDeriv_succ, iteratedDeriv_one, hV, h1.deriv, sq]
  refine ((hasDerivAt_gaussWeierstrass hν ht h4 x).log (hU0 x)).congr_deriv ?_
  rw [hV2, hV, ← hU]
  ring

/-- **The derivative of `∂ₓ v` in the scale**: `∂ₛ ∂ₓ v = s (∂ₓ³ v + 2 ∂ₓ v ∂ₓ² v)`. -/
theorem hasDerivAt_deriv_log_integral_exp_comp_add_gaussianReal_scale (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun r => deriv v[f, r] x)
      (s * (iteratedDeriv 3 v[f, s] x +
        2 * deriv v[f, s] x * iteratedDeriv 2 v[f, s] x)) s := by
  obtain ⟨V, hVd⟩ : ∃ V : ℝ × ℝ → ℝ,
      V = fun p => Real.log (gaussWeierstrass ν[f] p.1 p.2) := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = s ^ 2 / 2 := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; positivity
  have hv (r : ℝ) (hr : r ≠ 0) : v[f, r] = fun y => V (r ^ 2 / 2, y) := funext fun y => by
    rw [hVd]
    exact congrArg Real.log (integral_exp_comp_add_gaussianReal_eq_gaussWeierstrass hf hr y)
  have hVs (y : ℝ) : ContDiffAt ℝ ∞ V (t, y) := by
    rw [hVd]
    exact contDiffAt_log_gaussWeierstrass hf hC ht y
  have hsp (r y : ℝ) (hV : ContDiffAt ℝ ∞ V (r, y)) :
      HasDerivAt (fun z => V (r, z)) (fderiv ℝ V (r, y) (0, 1)) y := by
    have hl : HasDerivAt (fun z : ℝ => (r, z)) ((0, 1) : ℝ × ℝ) y := by
      simpa using ((hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)).hasDerivAt
    exact (ContDiffAt.differentiableAt hV (by simp)).hasFDerivAt.comp_hasDerivAt y hl
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = v[f, s] := ⟨_, rfl⟩
  rw [← hW]
  have hWs : ContDiff ℝ ∞ W :=
    hW ▸ contDiff_log_integral_exp_comp_add_gaussianReal hf hC hs.ne'
  have hWV : W = fun y => V (t, y) := by rw [hW, ht_def]; exact hv s hs.ne'
  have h3 (y : ℝ) : HasDerivAt (fun r => V (r, y)) (iteratedDeriv 2 W y + deriv W y ^ 2) t := by
    rw [hWV, hVd]
    exact hasDerivAt_log_gaussWeierstrass hf hC ht y
  have h4 : HasDerivAt (fun y => iteratedDeriv 2 W y + deriv W y ^ 2)
      (iteratedDeriv 3 W x + 2 * deriv W x * iteratedDeriv 2 W x) x := by
    have h5 := (hWs.differentiable_iteratedDeriv 2
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2)) x).hasDerivAt
    have h6 := (hWs.differentiable_iteratedDeriv 1
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 1)) x).hasDerivAt
    rw [← iteratedDeriv_succ] at h5 h6
    rw [iteratedDeriv_one] at h6
    refine (h5.fun_add (h6.fun_pow 2)).congr_deriv ?_
    simp
  have h1 := ContDiffAt.hasDerivAt_fderiv_apply_snd
    (ContDiffAt.of_le (hVs x) (WithTop.coe_le_coe.2 le_top)) (Eventually.of_forall h3) h4
  have h8 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := by
    simpa using (hasDerivAt_pow 2 s).div_const 2
  rw [ht_def] at h1
  refine ((h1.comp s h8).congr_of_eventuallyEq ?_).congr_deriv (mul_comm _ _)
  filter_upwards [isOpen_ne.mem_nhds hs.ne'] with r hr
  rw [hv r hr]
  have hc : ContDiffAt ℝ ∞ V (r ^ 2 / 2, x) := by
    rw [hVd]
    exact contDiffAt_log_gaussWeierstrass hf hC (by positivity) x
  exact (hsp _ _ hc).deriv

/-- **The derivative of a smoothed log-likelihood is Lipschitz in the scale**, uniformly in the
point and in the weight. -/
theorem exists_lipschitzOnWith_deriv_log_integral_exp_comp_add_gaussianReal (C : ℝ) {a : ℝ}
    (b : ℝ) (ha : 0 < a) :
    ∃ Λ : ℝ≥0, ∀ f : ℝ → ℝ, Measurable f → (∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) → ∀ x,
      LipschitzOnWith Λ (fun s => deriv v[f, s] x) (Icc a b) := by
  obtain ⟨D₁, h1⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C b ha
    one_ne_zero
  obtain ⟨D₂, h2⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C b ha
    two_ne_zero
  obtain ⟨D₃, h3⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C b ha
    three_ne_zero
  refine ⟨(b * (D₃ + 2 * D₁ * D₂)).toNNReal, fun f hf hC x => ?_⟩
  refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun s hs =>
    (hasDerivAt_deriv_log_integral_exp_comp_add_gaussianReal_scale hf hC
      (ha.trans_le hs.1) x).hasDerivWithinAt) fun s hs => ?_
  have hs0 : 0 < s := ha.trans_le hs.1
  have hsa : a ≤ |s| := (abs_of_pos hs0).symm ▸ hs.1
  have hsb : |s| ≤ b := (abs_of_pos hs0).symm ▸ hs.2
  have e1 := h1 s hsa hsb f hf hC x
  have e2 := h2 s hsa hsb f hf hC x
  have e3 := h3 s hsa hsb f hf hC x
  rw [iteratedDeriv_one] at e1
  have hD₁ : 0 ≤ D₁ := (abs_nonneg _).trans e1
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal', abs_mul,
    abs_of_pos hs0]
  refine le_max_of_le_left (mul_le_mul hs.2 ((abs_add_le _ _).trans (add_le_add e3 ?_))
    (abs_nonneg _) (hs0.le.trans hs.2))
  rw [abs_mul, abs_mul, abs_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left e1 zero_le_two) e2 (abs_nonneg _)
    (mul_nonneg zero_le_two hD₁)

end ProbabilityTheory
