/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# An exponential linear weight shifts a Gaussian measure

Let `ν` be the Gaussian measure of variance `1 / s` on a finite-dimensional real inner product
space, the law of `x / √s` for a standard Gaussian vector `x`. The weight `exp ⟪a, v⟫` moves `ν` by
`a / s` and multiplies its mass by `exp (‖a‖² / (2 s))` (the Cameron-Martin formula).

## Main results

* `ProbabilityTheory.integral_smul_exp_inner_map_inv_sqrt_smul_stdGaussian`: the formula, for
  functions with values in a real normed space.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, Section 3.1.
-/

public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Cameron-Martin formula for a rescaled standard Gaussian.** If `x` is a standard Gaussian
vector and `v = x / √s`, then `E [exp ⟪a, v⟫ f(v)] = exp (‖a‖² / (2 s)) E f((x + a / √s) / √s)`. -/
theorem integral_smul_exp_inner_map_inv_sqrt_smul_stdGaussian {s : ℝ} (hs : 0 < s) (a : E)
    (f : E → V) :
    ∫ v, Real.exp ⟪a, v⟫ • f v ∂(stdGaussian E).map (fun x => (Real.sqrt s)⁻¹ • x) =
      Real.exp (‖a‖ ^ 2 / (2 * s)) •
        ∫ x, f ((Real.sqrt s)⁻¹ • (x + (Real.sqrt s)⁻¹ • a)) ∂stdGaussian E := by
  have hmap : ∫ x, f ((Real.sqrt s)⁻¹ • (x + (Real.sqrt s)⁻¹ • a)) ∂stdGaussian E =
      ∫ v, f (v + s⁻¹ • a) ∂(stdGaussian E).map (fun x => (Real.sqrt s)⁻¹ • x) := by
    have he : MeasurableEmbedding fun x : E => (Real.sqrt s)⁻¹ • x :=
      (MeasurableEquiv.smul₀ (Real.sqrt s)⁻¹ (by positivity)).measurableEmbedding
    rw [he.integral_map]
    simp only [smul_add, smul_smul, ← mul_inv, Real.mul_self_sqrt hs.le]
  rw [hmap, integral_map_inv_sqrt_smul_stdGaussian_eq_smul hs,
    integral_map_inv_sqrt_smul_stdGaussian_eq_smul hs, smul_comm]
  congr 1
  rw [← integral_sub_right_eq_self
    (fun z => Real.exp (-(s * ‖z‖ ^ 2 / 2)) • f (z + s⁻¹ • a)) (s⁻¹ • a), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [sub_add_cancel, smul_smul, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul_of_nonneg (by positivity)]
  field_simp
  ring

end ProbabilityTheory
