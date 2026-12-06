/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.PoincareApproximation
public import LeanMachineLearning.ForMathlib.Probability.StdGaussianRadial

/-!
# Gaussian Poincaré inequality

The standard Gaussian satisfies the Brascamp--Lieb bound with coefficient one.
A continuous affine map changes the coefficient by the squared operator norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian Poincaré inequality** with sharp coefficient one on a finite-dimensional real
inner product space. -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian {f : E → ℝ}
    (hf : LocallyLipschitz f) (hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) (stdGaussian E)) :
    MemLp f 2 (stdGaussian E) ∧
      Var[f; stdGaussian E] ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let H : E → ℝ := fun x => ‖x‖ ^ 2 / 2 - Real.log c
  have hc : 0 < c := by dsimp [c]; positivity
  have hp (x : E) : Real.exp (-H x) = c * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [show -H x = Real.log c + (-‖x‖ ^ 2 / 2) by dsimp only [H]; ring, Real.exp_add,
      Real.exp_log hc]
  have hμ : stdGaussian E =
      (volume : Measure E).withDensity (fun x => ENNReal.ofReal (Real.exp (-H x))) := by
    simpa only [hp] using (stdGaussian_eq_withDensity (E := E))
  have hm : Measurable (fun x => Real.exp (-H x)) := by
    simp only [H]
    fun_prop
  have hL : ∫⁻ x : E, ENNReal.ofReal (Real.exp (-H x)) = 1 := by
    have h := withDensity_apply (μ := (volume : Measure E))
      (fun x => ENNReal.ofReal (Real.exp (-H x))) MeasurableSet.univ
    rw [← hμ, measure_univ, Measure.restrict_univ] at h
    exact h.symm
  have hZ : Integrable (fun x => Real.exp (-H x)) (volume : Measure E) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun _ => Real.exp_nonneg _)).mp (hL.trans_ne ENNReal.one_ne_top)
  have hZ1 : ∫ x : E, Real.exp (-H x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
      hm.aestronglyMeasurable, hL, ENNReal.toReal_one]
  have hTilt : (volume : Measure E).tilted (fun x => -H x) = stdGaussian E := by
    rw [Measure.tilted, hZ1, hμ]
    simp only [div_one]
  have hmid (x y : E) : (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤
      (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)) := by
    simp only [H, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [parallelogram_law_with_norm ℝ x y]
  have h := memLp_and_variance_le_integral_norm_fderiv_sq_of_locallyLipschitz_of_midpoint_gap
    (μ₀ := (volume : Measure E)) (C := univ) (κ := 1 / 2) (H := H) convex_univ MeasurableSet.univ
    hZ.integrableOn (Measure.measure_univ_ne_zero.mpr (NeZero.ne _))
    (fun x _ y _ => hmid x y) (by norm_num) hf
  have hh := h (by simpa only [Measure.restrict_univ, hTilt] using hi)
  simpa only [Measure.restrict_univ, hTilt, show (2 * (1 / 2) : ℝ) = 1 by norm_num,
    inv_one, one_mul] using hh

/-- The Poincaré bound for an affine image of a standard Gaussian. The target may be an
arbitrary real normed space. Almost-everywhere differentiability is measured under the image
law, which may be singular. -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_map_stdGaussian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (m : F) (T : E →L[ℝ] F) {f : F → ℝ} (hf : LocallyLipschitz f)
    (hd : ∀ᵐ y ∂(stdGaussian E).map (fun x => m + T x), DifferentiableAt ℝ f y)
    (hi : Integrable (fun y => ‖fderiv ℝ f y‖ ^ 2) ((stdGaussian E).map (fun x => m + T x))) :
    let G := (stdGaussian E).map (fun x => m + T x)
    MemLp f 2 G ∧ Var[f; G] ≤ ‖T‖ ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂G := by
  let Y (x : E) : F := m + T x
  let X : E → ℝ := f ∘ Y
  have hY : LipschitzWith ‖T‖₊ Y := by
    simpa only [zero_add] using (LipschitzWith.const m).add T.lipschitzWith
  have hYm : Measurable Y := hY.continuous.measurable
  have hX : LocallyLipschitz X := hf.comp hY.locallyLipschitz
  have hgrad : ∀ᵐ x ∂stdGaussian E,
      ‖fderiv ℝ X x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖fderiv ℝ f (Y x)‖ ^ 2 := by
    filter_upwards [ae_of_ae_map hYm.aemeasurable hd] with x hx
    have hy : HasFDerivAt Y T x := T.hasFDerivAt.const_add m
    have heq : fderiv ℝ X x = (fderiv ℝ f (Y x)).comp T :=
      (hx.hasFDerivAt.comp x hy).fderiv
    rw [heq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [mul_comm] using (fderiv ℝ f (Y x)).opNorm_comp_le T) 2
  have hmajor : Integrable (fun x => ‖T‖ ^ 2 * ‖fderiv ℝ f (Y x)‖ ^ 2) (stdGaussian E) :=
    (hi.comp_measurable hYm).const_mul _
  have hmeas : Measurable (fun x => ‖fderiv ℝ X x‖ ^ 2) :=
    (measurable_fderiv ℝ X).norm.pow_const 2
  have hin : Integrable (fun x => ‖fderiv ℝ X x‖ ^ 2) (stdGaussian E) :=
    hmajor.mono' hmeas.aestronglyMeasurable (hgrad.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖fderiv ℝ X x‖)]
      exact hx)
  obtain ⟨hL, hv⟩ := memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian hX hin
  have hfM := hf.continuous.measurable.aestronglyMeasurable
    (μ := (stdGaussian E).map Y)
  refine ⟨(memLp_map_measure_iff hfM hYm.aemeasurable).mpr hL, ?_⟩
  rw [variance_map hfM.aemeasurable hYm.aemeasurable,
    integral_map hYm.aemeasurable hi.aestronglyMeasurable, ← integral_const_mul]
  exact hv.trans (integral_mono_ae hin hmajor hgrad)

end ProbabilityTheory
