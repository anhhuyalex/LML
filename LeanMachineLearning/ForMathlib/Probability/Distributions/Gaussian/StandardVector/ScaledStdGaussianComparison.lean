/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Comparison of Gaussian measures of different variances

The Gaussian measures of variance `1 / a` and `1 / b` on a Euclidean space of dimension `d` have
the density ratio `(a / b) ^ (d / 2) exp (-(a - b) ‖z‖² / 2)`. On a set where
`(a - b) ‖z‖² ≥ R`, the first measure is therefore at most
`(a / b) ^ (d / 2) exp (-R / 2)` times the second. This is the exponential Chebyshev inequality for
the squared norm, restricted to a set, and it covers large and small norms.

## Main results

* `ProbabilityTheory.measureReal_map_inv_sqrt_smul_stdGaussian_le_mul`: the comparison.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4.
-/

public section

open MeasureTheory Module Set

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Change of the variance of a Gaussian measure on a set.** -/
theorem measureReal_map_inv_sqrt_smul_stdGaussian_le_mul {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    {B : Set E} (hB : MeasurableSet B) (hR : ∀ z ∈ B, R ≤ (a - b) * ‖z‖ ^ 2) :
    ((stdGaussian E).map fun x => (Real.sqrt a)⁻¹ • x).real B ≤
      (a / b) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(R / 2)) *
        ((stdGaussian E).map fun x => (Real.sqrt b)⁻¹ • x).real B := by
  have hc : 0 ≤ (a / b) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(R / 2)) := by positivity
  have hfin : IsFiniteMeasure ((stdGaussian E).map fun x => (Real.sqrt b)⁻¹ • x) := inferInstance
  have key : ((stdGaussian E).map fun x => (Real.sqrt a)⁻¹ • x) B ≤
      ENNReal.ofReal ((a / b) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(R / 2))) *
        ((stdGaussian E).map fun x => (Real.sqrt b)⁻¹ • x) B := by
    simp only [map_inv_sqrt_smul_stdGaussian_eq_withDensity ha,
      map_inv_sqrt_smul_stdGaussian_eq_withDensity hb, withDensity_apply _ hB]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' hB fun z hz => ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (a / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) =
        (a / b) ^ ((finrank ℝ E : ℝ) / 2) * (b / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    have h2 : Real.exp (-(a * ‖z‖ ^ 2 / 2)) ≤
        Real.exp (-(R / 2)) * Real.exp (-(b * ‖z‖ ^ 2 / 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hR z hz])
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    ring
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B)) key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h

end ProbabilityTheory
