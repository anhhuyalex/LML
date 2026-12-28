/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.BoundedVariation
import TauCeti.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Stein's identity for locally Lipschitz functions

`E [g f (g)] = v E [f' (g)]` for `g ~ N (0, v)` and a locally Lipschitz `f`, with `f'` the
almost everywhere derivative. Unlike the version for everywhere differentiable functions, this
applies to the rectified linear unit and other piecewise smooth functions.

## Main results

* `MeasureTheory.integral_deriv_eq_zero_of_locallyLipschitz`: the derivative of an integrable
  locally Lipschitz function on the line, if integrable, has integral zero.
* `LocallyLipschitz.integral_id_mul_gaussianReal`.

## References

* C. Stein, *Estimation of the mean of a multivariate normal distribution*, Annals of
  Statistics 9 (1981), Lemma 1.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- A locally Lipschitz function on the line is differentiable almost everywhere. -/
theorem LocallyLipschitz.ae_differentiableAt_real {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : ℝ → V} (hF : LocallyLipschitz F) :
    ∀ᵐ x, DifferentiableAt ℝ F x := by
  refine LocallyBoundedVariationOn.ae_differentiableAt fun a b _ _ => ?_
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := a) (b := b))
  rw [univ_inter]
  rcases le_or_gt a b with h | h
  · simpa only [inter_self] using
      hK.locallyBoundedVariationOn a b (left_mem_Icc.2 h) (right_mem_Icc.2 h)
  · rw [Icc_eq_empty h.not_ge]
    simp [BoundedVariationOn]

/-- The derivative of an integrable locally Lipschitz function with integrable derivative
integrates to zero: the function has limits at `± ∞`, which integrability forces to vanish. -/
theorem MeasureTheory.integral_deriv_eq_zero_of_locallyLipschitz {F : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hi : Integrable F) (hd : Integrable (deriv F)) :
    ∫ x, deriv F x = 0 := by
  have hftc (a b : ℝ) : ∫ x in a..b, deriv F x = F b - F a := by
    obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc (a := a) (b := b))
    exact hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have htop : Tendsto F atTop (𝓝 (F 0 + ∫ x in Ioi 0, deriv F x)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hd.integrableOn tendsto_id).const_add
      (F 0)).congr fun b => ?_
    rw [hftc, id, add_sub_cancel]
  have hbot : Tendsto F atBot (𝓝 (F 0 - ∫ x in Iic 0, deriv F x)) := by
    refine ((intervalIntegral_tendsto_integral_Iic 0 hd.integrableOn tendsto_id).const_sub
      (F 0)).congr fun a => ?_
    rw [hftc, id, sub_sub_cancel]
  have h1 := (hi.integrableAtFilter atTop).eq_zero_of_tendsto
    (fun s hs => by
      obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
      exact measure_mono_top (show Ici a ⊆ s from ha) Real.volume_Ici) htop
  have h2 := (hi.integrableAtFilter atBot).eq_zero_of_tendsto
    (fun s hs => by
      obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
      exact measure_mono_top (show Iic a ⊆ s from ha) Real.volume_Iic) hbot
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hd.integrableOn hd.integrableOn]
  linarith

open ProbabilityTheory in
/-- **Stein's identity for locally Lipschitz functions.** -/
theorem LocallyLipschitz.integral_id_mul_gaussianReal {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {v : ℝ≥0} (hxf : Integrable (fun x => x * f x) (gaussianReal 0 v))
    (hdf : Integrable (deriv f) (gaussianReal 0 v)) :
    ∫ x, x * f x ∂gaussianReal 0 v = v * ∫ x, deriv f x ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var, integral_dirac]
  set p := gaussianPDFReal 0 v with hp
  have hdens {g : ℝ → ℝ} : Integrable g (gaussianReal 0 v) ↔
      Integrable (fun x => p x * g x) := by
    rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, hp]
  have hfint : Integrable f (gaussianReal 0 v) :=
    integrable_of_integrable_id_mul hf.continuous hxf
  have hpd (x : ℝ) : HasDerivAt p (-(x / v) * p x) x := by
    simpa only [sub_zero, neg_div] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x
  have hpC : ContDiff ℝ 1 p := by
    rw [hp, gaussianPDFReal_def]
    fun_prop
  have hF : LocallyLipschitz fun x => p x * f x :=
    ((contDiff_mul : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 * q.2).locallyLipschitz.comp
      (hpC.locallyLipschitz.prodMk hf) :)
  have hae : deriv (fun x => p x * f x) =ᵐ[volume]
      fun x => p x * deriv f x - p x * (x * f x) / v := by
    filter_upwards [hf.ae_differentiableAt_real] with x hx
    rw [((hpd x).fun_mul hx.hasDerivAt).deriv]
    ring
  have hi2 := (hdens.1 hxf).div_const (v : ℝ)
  have h := integral_deriv_eq_zero_of_locallyLipschitz hF (hdens.1 hfint)
    (((hdens.1 hdf).sub hi2).congr hae.symm)
  rw [integral_congr_ae hae, integral_sub (hdens.1 hdf) hi2, integral_div, sub_eq_zero] at h
  simp only [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul, ← hp]
  rw [h, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hv)]
