/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzTranslate
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Deriv

/-!
# Derivatives and the distribution function of a real law

* `ProbabilityTheory.hasDerivAt_cdf_withDensity`: the derivative of the distribution function is the
  density, where the density is continuous. `ProbabilityTheory.hasDerivAt_cdf_gaussianReal` is the
  Gaussian case.
* `ProbabilityTheory.strictConvexOn_cdf_gaussianReal`: the Gaussian distribution function is
  strictly convex on the left of the mean.
* `ProbabilityTheory.measure_singleton_eq_zero_of_continuousAt_cdf`: no atom at a point of
  continuity.
* `ProbabilityTheory.hasDerivAt_integral_abs_add`: the derivative of `m ↦ 𝔼 |h + m|` is
  `𝔼 sign (h + m)`, which is `1 - 2 ℙ (h ≤ -m)` by `ProbabilityTheory.integral_sign_add_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ProbabilityTheory

/-- **The derivative of the distribution function is the density.** Let the law have the density
`p`, and let `p` be continuous at `x`. -/
theorem hasDerivAt_cdf_withDensity {p : ℝ → ℝ} (hp : Integrable p) (h0 : ∀ᵐ t, 0 ≤ p t)
    [IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (p t))] {x : ℝ}
    (hx : ContinuousAt p x) :
    HasDerivAt (cdf (volume.withDensity fun t => ENNReal.ofReal (p t))) (p x) x := by
  have h : ∀ y, cdf (volume.withDensity fun t => ENNReal.ofReal (p t)) y =
      (∫ t in Iic x, p t) + ∫ t in x..y, p t := fun y => by
    rw [← intervalIntegral.integral_Iic_sub_Iic hp.integrableOn hp.integrableOn, cdf_eq_real,
      measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hp.integrableOn (ae_restrict_of_ae h0),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae h0))]
    ring
  rw [funext h]
  exact (intervalIntegral.integral_hasDerivAt_right hp.intervalIntegrable
    (hp.aestronglyMeasurable.stronglyMeasurableAtFilter) hx).const_add _

/-- The distribution function of `N(μ, v)` with `v > 0` has the Gaussian density as derivative. -/
theorem hasDerivAt_cdf_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal μ v)) (gaussianPDFReal μ v x) x := by
  have h : gaussianReal μ v = volume.withDensity fun t => ENNReal.ofReal (gaussianPDFReal μ v t) :=
    gaussianReal_of_var_ne_zero μ hv
  have : IsProbabilityMeasure (volume.withDensity fun t =>
      ENNReal.ofReal (gaussianPDFReal μ v t)) := h ▸ inferInstance
  rw [h]
  exact hasDerivAt_cdf_withDensity (integrable_gaussianPDFReal μ v)
    (ae_of_all _ (gaussianPDFReal_nonneg μ v)) (Continuous.continuousAt (by
      rw [gaussianPDFReal_def]; fun_prop))

/-- The distribution function of `N(μ, v)` with `v > 0` is strictly convex on `(-∞, μ]`. -/
theorem strictConvexOn_cdf_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictConvexOn ℝ (Iic μ) (cdf (gaussianReal μ v)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic μ)
    (fun x _ => (hasDerivAt_cdf_gaussianReal μ hv x).continuousAt.continuousWithinAt)
    fun x hx y hy hxy => ?_
  rw [interior_Iic, mem_Iio] at hx hy
  rw [(hasDerivAt_cdf_gaussianReal μ hv x).deriv, (hasDerivAt_cdf_gaussianReal μ hv y).deriv]
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  simp only [gaussianPDFReal]
  gcongr _ * Real.exp (-?_ / _)
  nlinarith

/-- A law has no atom at a point where its distribution function is continuous. -/
theorem measure_singleton_eq_zero_of_continuousAt_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x : ℝ} (h : ContinuousAt (cdf μ) x) : μ {x} = 0 := by
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton,
    leftLim_eq_of_tendsto h.continuousWithinAt.tendsto, sub_self, ENNReal.ofReal_zero]

/-- The derivative of `m ↦ 𝔼 |h + m|` is `𝔼 sign (h + m)`, if the law of `h` has no atom at
`-m`. -/
theorem hasDerivAt_integral_abs_add {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {m : ℝ} (hm : μ {-m} = 0) :
    HasDerivAt (fun m => ∫ h, |h + m| ∂μ) (∫ h, (SignType.sign (h + m) : ℝ) ∂μ) m := by
  have hne : ∀ᵐ h ∂μ, h + m ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with h hh h0
    exact hh (eq_neg_of_add_eq_zero_left h0)
  refine (LipschitzWith.hasDerivAt_integral_comp_add (C := 1) ?_ (hμ.add (integrable_const m)).abs
    (Measurable.aestronglyMeasurable ?_) (hne.mono fun h hh => hasDerivAt_abs hh)).2
  · exact .of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y
  · have h1 : Monotone fun x : ℝ => (SignType.sign x : ℝ) := fun x y h => by
      have := SignType.sign.monotone h
      beta_reduce
      generalize SignType.sign x = a, SignType.sign y = b at this ⊢
      revert this
      cases a <;> cases b <;> simp +decide
    exact h1.measurable.comp (by fun_prop)

/-- `𝔼 sign (h + m) = 1 - 2 ℙ (h ≤ -m)`, if the law of `h` has no atom at `-m`. -/
theorem integral_sign_add_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ} (hm : μ {-m} = 0) :
    ∫ h, (SignType.sign (h + m) : ℝ) ∂μ = 1 - 2 * cdf μ (-m) := by
  have h1 : (fun h => (SignType.sign (h + m) : ℝ)) =ᵐ[μ]
      fun h => 1 - 2 * (Iic (-m)).indicator (1 : ℝ → ℝ) h := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with h hh
    have hne : h ≠ -m := hh
    rcases lt_or_gt_of_ne hne with h2 | h2
    · simp [show h + m < 0 by linarith, h2.le]
      norm_num
    · simp [show 0 < h + m by linarith, h2]
  have hi : Integrable ((Iic (-m)).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [integral_congr_ae h1, integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_indicator_one measurableSet_Iic, cdf_eq_real]
  simp

end ProbabilityTheory
