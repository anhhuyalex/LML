/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzTranslate
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Derivatives and the distribution function of a real law

* `ProbabilityTheory.strictConvexOn_cdf_gaussianReal`: the Gaussian distribution function is
  strictly convex on the left of the mean.
* `ProbabilityTheory.hasDerivAt_integral_abs_add`: the derivative of `m ↦ 𝔼 |h + m|` is
  `𝔼 sign (h + m)`, which is `1 - 2 ℙ (h ≤ -m)` by `ProbabilityTheory.integral_sign_add_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ProbabilityTheory

/-- The distribution function of `N(μ, v)` with `v > 0` is strictly convex on `(-∞, μ]`. -/
theorem strictConvexOn_cdf_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictConvexOn ℝ (Iic μ) (cdf (gaussianReal μ v)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic μ)
    (fun x _ =>
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ hv x).continuousAt.continuousWithinAt)
    fun x hx y hy hxy => ?_
  rw [interior_Iic, mem_Iio] at hx hy
  rw [(TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ hv x).deriv,
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ hv y).deriv]
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  simp only [gaussianPDFReal]
  gcongr _ * Real.exp (-?_ / _)
  nlinarith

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
  rw [integral_congr_ae h1, integral_const_sub_of_isProbabilityMeasure μ 1
      (fun h => 2 * (Iic (-m)).indicator (1 : ℝ → ℝ) h) (hi.const_mul 2),
    integral_const_mul, integral_indicator_one measurableSet_Iic, cdf_eq_real]

end ProbabilityTheory
