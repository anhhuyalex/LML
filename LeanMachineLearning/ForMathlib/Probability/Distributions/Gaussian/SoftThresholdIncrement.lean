/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SmoothedPosPart
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare

/-!
# Increments of soft thresholding between correlated Gaussians

State evolution of approximate message passing for the lasso, taken at two consecutive times, maps
the mean squared increment `𝔼 (Z_t - Z_{t-1})²` of the effective noise to
`δ⁻¹ 𝔼 (η_θ (X + Z_t) - η_θ (X + Z_{t-1}))²`. This file shows that the second moment of the
increment of soft thresholding is at most `𝔼 (Z_t - Z_{t-1})²` times the probability of not
thresholding. Since that probability is below `δ` at a calibrated threshold, the increments decay
geometrically once the variance of the noise is stationary.

## Main results

* `ProbabilityTheory.integral_sq_softThreshold_increment_le`: the bound.
* `ProbabilityTheory.softThreshold_stateEvolution_increment_contraction`: at a calibrated
  threshold the two-time state evolution map contracts.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory 58,
  2012, Theorem 4.2 and Lemma 5.7, which obtain `𝔼 (Z_t - Z_{t-1})² → 0` from convexity of the
  two-time map. The bound here is in none of the sources known to us; it follows from the Gaussian
  Poincaré inequality.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped NNReal

namespace ProbabilityTheory

private theorem lipschitzWith_softThreshold_add {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    LipschitzWith 1 fun t => softThreshold θ (x + t) := by
  simpa [Function.comp_def] using
    (lipschitzWith_softThreshold hθ).comp (isometry_add_left x).lipschitzWith

/-- The derivative of soft thresholding vanishes below the threshold and is at most `1` above. -/
private theorem norm_fderiv_softThreshold_add_sq_le {θ x t : ℝ} (hθ : 0 ≤ θ) (ht : |x + t| ≠ θ) :
    ‖fderiv ℝ (fun t => softThreshold θ (x + t)) t‖ ^ 2 ≤
      {t : ℝ | θ < |x + t|}.indicator 1 t := by
  rcases ht.lt_or_gt with h | h
  · have h0 : (fun t => softThreshold θ (x + t)) =ᶠ[nhds t] fun _ => 0 := by
      have hopen : IsOpen {s : ℝ | |x + s| < θ} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds h] with s (hs : |x + s| < θ)
      have h1 := abs_lt.1 hs
      rw [softThreshold_eq_max_sub_max hθ, max_eq_right (by linarith [h1.2]),
        max_eq_right (by linarith [h1.1]), sub_zero]
    rw [h0.fderiv_eq, indicator_of_notMem (show t ∉ {t : ℝ | θ < |x + t|} from h.not_gt)]
    simp
  · rw [indicator_of_mem (show t ∈ {t : ℝ | θ < |x + t|} from h), Pi.one_apply]
    simpa using pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_softThreshold_add hθ x) (x₀ := t)) 2

/-- A nondegenerate Gaussian combination avoids the two points `|x + ·| = θ` almost surely. -/
private theorem ae_abs_add_linear_ne (θ x a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ p ∂(gaussianReal 0 1).prod (gaussianReal 0 1), |x + (a * p.1 + b * p.2)| ≠ θ := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hm : MeasurableSet {p : ℝ × ℝ | |x + (a * p.1 + b * p.2)| ≠ θ} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  refine ae_of_all _ fun u => ?_
  have h : {v : ℝ | ¬ |x + (a * u + b * v)| ≠ θ} ⊆
      {(θ - x - a * u) / b, (-θ - x - a * u) / b} := by
    intro v hv
    rcases abs_cases (x + (a * u + b * v)) with ⟨h, -⟩ | ⟨h, -⟩
    · refine Or.inl ?_
      rw [eq_div_iff hb]
      linarith [not_not.1 hv]
    · refine Or.inr (mem_singleton_iff.2 ?_)
      rw [eq_div_iff hb]
      linarith [not_not.1 hv]
  exact measure_mono_null h ((toFinite _).measure_zero _)

/-- **Increment of soft thresholding between correlated Gaussians.** For independent standard
Gaussians `U`, `V` and the pair `Z, Z' = a U ± b V`,
`𝔼 (η_θ (x + Z) - η_θ (x + Z'))² ≤ 𝔼 (Z - Z')² · P(θ < |x + Z|)`, where `𝔼 (Z - Z')² = 4 b²`. -/
theorem integral_sq_softThreshold_increment_le {θ : ℝ} (hθ : 0 ≤ θ) (x a b : ℝ) :
    ∫ p, (softThreshold θ (x + (a * p.1 + b * p.2)) -
        softThreshold θ (x + (a * p.1 - b * p.2))) ^ 2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
      4 * b ^ 2 * ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p | θ < |x + (a * p.1 + b * p.2)|} := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have h := integral_sq_comp_add_sub_comp_sub_le (E := ℝ) (lipschitzWith_softThreshold_add hθ x) a b
  simp only [TauCeti.Probability.stdGaussian_real, smul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hm : MeasurableSet {p : ℝ × ℝ | θ < |x + (a * p.1 + b * p.2)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator_one hm]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    ((integrable_const (1 : ℝ)).indicator hm) ?_
  filter_upwards [ae_abs_add_linear_ne θ x a hb] with p hp
  exact norm_fderiv_softThreshold_add_sq_le hθ hp

/-- A linear combination of two independent standard Gaussians has the law of `τ Z`, where
`τ² = a² + b²`. -/
private theorem map_linear_prod_gaussianReal {a b τ : ℝ} (hab : a ^ 2 + b ^ 2 = τ ^ 2) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p => a * p.1 + b * p.2) =
      (gaussianReal 0 1).map (fun z => τ * z) := by
  have h : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p => a * p.1 + b * p.2) =
      ((gaussianReal 0 1).map (a * ·)) ∗ ((gaussianReal 0 1).map (b * ·)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h, gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_map_const_mul,
    gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · ext
    push_cast
    linear_combination hab

/-- **The two-time state evolution of the lasso contracts at a calibrated threshold.** Suppose
that `θ` and `τ` satisfy the calibration equation for a penalty `lam > 0`, and let
`q = δ⁻¹ 𝔼 P(θ < |X + τ Z|)`. Then `q < 1`, and for effective noises `Z, Z' = a U ± b V` with
variance `τ²`, the next mean squared increment `δ⁻¹ 𝔼 (η_θ (X + Z) - η_θ (X + Z'))²` is at most
`q` times the current one, `𝔼 (Z - Z')² = 4 b²`. -/
theorem softThreshold_stateEvolution_increment_contraction {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ θ τ lam : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hlam : 0 < lam)
    (hcal : θ * (1 - δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μ) = lam)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = τ ^ 2) :
    δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μ < 1 ∧
      δ⁻¹ * ∫ x, ∫ p, (softThreshold θ (x + (a * p.1 + b * p.2)) -
          softThreshold θ (x + (a * p.1 - b * p.2))) ^ 2
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ∂μ ≤
        (δ⁻¹ * ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μ) * (4 * b ^ 2) := by
  constructor
  · rw [← hcal] at hlam
    exact sub_pos.1 (pos_of_mul_pos_right hlam hθ.le)
  have hlaw (x : ℝ) : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p | θ < |x + (a * p.1 + b * p.2)|} = (gaussianReal 0 1).real {z | θ < |x + τ * z|} := by
    have hs : MeasurableSet {t : ℝ | θ < |x + t|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have h := congrArg (fun m : Measure ℝ => m.real {t | θ < |x + t|})
      (map_linear_prod_gaussianReal hab)
    simp only [map_measureReal_apply (show Measurable fun p : ℝ × ℝ => a * p.1 + b * p.2 by
      fun_prop) hs, map_measureReal_apply (measurable_const_mul τ) hs] at h
    exact h
  have hP : Integrable (fun x => (gaussianReal 0 1).real {z | θ < |x + τ * z|}) μ := by
    have hs : MeasurableSet {w : ℝ × ℝ | θ < |w.1 + τ * w.2|} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine Integrable.of_bound
      (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [mul_assoc, mul_comm (∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μ),
    ← integral_const_mul (4 * b ^ 2)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun x => integral_nonneg fun p => sq_nonneg _) (hP.const_mul _)
    (ae_of_all _ fun x => ?_)) (inv_nonneg.2 hδ.le)
  exact (integral_sq_softThreshold_increment_le hθ.le x a b).trans_eq (by rw [hlaw])

end ProbabilityTheory
