/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# The self-overlap minus the overlap of two replicas, for one spin

In Section 8.5 of the book the difference of the means of the self-overlap and of the overlap of two
replicas is written as `1 / (2 N)` times the sum of the variances of the spins, in the formulas
(8.141) and (8.143). The factor must be `1 / N`. This file has a counterexample to the printed
formulas with one spin: a centred Gaussian spin conditioned on `[-1, 1]`. This measure has the form
of Theorem 8.5.9 with `N = 1`, `U = 0`, `a₁ = 0` and `C = [-1, 1]`. The truncation `ψ` at a level of
at least `1` does not change the spin.

## Main results

* `SpinGlasses.integral_sq_sub_integral_mul_eq_variance`: the correct formula for one spin.
* `SpinGlasses.variance_id_cond_gaussianReal_pos`: the variance is positive.
* `SpinGlasses.integral_sq_sub_integral_mul_ne_half_variance`: the printed formula is false.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 8.5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SpinGlasses

/-- The mean square minus the mean product of two independent copies is the variance. -/
theorem integral_sq_sub_integral_mul_eq_variance {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : MemLp id 2 G) :
    ∫ x, x ^ 2 ∂G - ∫ p : ℝ × ℝ, p.1 * p.2 ∂(G.prod G) = Var[id; G] := by
  rw [variance_eq_sub hG, integral_prod_mul (fun x : ℝ => x) fun x : ℝ => x, ← sq]
  rfl

variable {v : ℝ≥0}

/-- A Gaussian measure gives a positive mass to `[-1, 1]`. -/
private theorem gaussianReal_Icc_ne_zero (hv : v ≠ 0) : gaussianReal 0 v (Icc (-1) 1) ≠ 0 := by
  intro h
  have h' := (gaussianReal_absolutelyContinuous' 0 hv) h
  rw [Real.volume_Icc] at h'
  norm_num at h'

/-- A centred Gaussian spin conditioned on `[-1, 1]` is square integrable. -/
private theorem memLp_id_cond_gaussianReal (hv : v ≠ 0) :
    MemLp id 2 (gaussianReal 0 v)[|Icc (-1) 1] := by
  have := cond_isProbabilityMeasure (gaussianReal_Icc_ne_zero hv)
  exact .of_bound aestronglyMeasurable_id 1
    ((ae_cond_mem measurableSet_Icc).mono fun x hx => abs_le.2 hx)

/-- A centred Gaussian spin conditioned on `[-1, 1]` is not constant. -/
theorem variance_id_cond_gaussianReal_pos (hv : v ≠ 0) :
    0 < Var[id; (gaussianReal 0 v)[|Icc (-1) 1]] := by
  have := cond_isProbabilityMeasure (gaussianReal_Icc_ne_zero hv)
  refine (variance_nonneg _ _).lt_of_ne' fun h => ?_
  have h1 := ae_eq_integral_of_variance_eq_zero (memLp_id_cond_gaussianReal hv) h
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  obtain ⟨x, hx1, hx2⟩ := (h1.and (cond_absolutelyContinuous.ae_le
    (Measure.ae_ne (gaussianReal 0 v) (∫ x, id x ∂(gaussianReal 0 v)[|Icc (-1) 1])))).exists
  exact hx2 hx1

/-- **The formulas (8.141) and (8.143) are false with the factor `1 / 2`.** For one centred Gaussian
spin conditioned on `[-1, 1]` the difference of the means of the self-overlap and of the overlap is
not half of the variance. -/
theorem integral_sq_sub_integral_mul_ne_half_variance (hv : v ≠ 0) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v)[|Icc (-1) 1] - ∫ p : ℝ × ℝ, p.1 * p.2
      ∂((gaussianReal 0 v)[|Icc (-1) 1].prod (gaussianReal 0 v)[|Icc (-1) 1]) ≠
      1 / 2 * Var[id; (gaussianReal 0 v)[|Icc (-1) 1]] := by
  have := cond_isProbabilityMeasure (gaussianReal_Icc_ne_zero hv)
  rw [integral_sq_sub_integral_mul_eq_variance (memLp_id_cond_gaussianReal hv)]
  linarith [variance_id_cond_gaussianReal_pos hv]

end SpinGlasses
