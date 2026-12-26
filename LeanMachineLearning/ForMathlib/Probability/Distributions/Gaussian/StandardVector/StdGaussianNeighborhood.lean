/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The neighbourhood of a set of Gaussian measure at least one half

Let `γ` be the standard Gaussian measure on a finite-dimensional real inner product space and let
`γ(A) ≥ 1 / 2`. All but `2 exp (-t² / 8)` of the mass lies within the distance `t ≥ 4` of `A`.
The constants do not depend on the dimension. This follows from the concentration of the distance
function, which is Lipschitz with constant one. The set `A` need not be measurable.

## Main results

* `ProbabilityTheory.measureReal_stdGaussian_le_infDist_le`: the bound.

## References

* M. Ledoux, *The Concentration of Measure Phenomenon*, AMS, 2001, Section 1.2.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Points far from a set of Gaussian measure at least `1 / 2` are rare.** -/
theorem measureReal_stdGaussian_le_infDist_le {A : Set E} (hA : 1 / 2 ≤ (stdGaussian E).real A)
    {t : ℝ} (ht : 4 ≤ t) :
    (stdGaussian E).real {x | t ≤ Metric.infDist x A} ≤ 2 * Real.exp (-t ^ 2 / 8) := by
  have hconc {s : ℝ} (hs : 0 ≤ s) :=
    TauCeti.Probability.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_stdGaussian E
      (Metric.lipschitz_infDist_pt A) hs
  set m := ∫ x, Metric.infDist x A ∂stdGaussian E with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => Metric.infDist_nonneg
  have hm2 : m ≤ 2 := by
    by_contra! h
    have h1 := hA.trans ((measureReal_mono fun x hx => ?_).trans (hconc hm0))
    · have h2 : Real.exp (-m ^ 2 / (2 * ((1 : NNReal) : ℝ) ^ 2)) ≤ Real.exp (-2) :=
        Real.exp_le_exp.2 (by
          rw [NNReal.coe_one]
          linarith only [mul_lt_mul'' h h zero_le_two zero_le_two])
      have h3 : Real.exp (-2) < 1 / 4 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num),
          show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have := mul_lt_mul'' Real.exp_one_gt_d9 Real.exp_one_gt_d9 (by norm_num) (by norm_num)
        exact lt_trans (by norm_num) this
      linarith only [h1, h2, h3]
    · rw [mem_ofPred_eq, Metric.infDist_zero_of_mem hx, zero_sub, abs_neg]
      exact le_abs_self m
  refine (measureReal_mono fun x hx => ?_).trans ((hconc (s := t / 2) (by positivity)).trans_eq ?_)
  · rw [mem_ofPred_eq]
    refine le_trans ?_ (le_abs_self _)
    linarith only [hx.out, hm2, ht]
  · rw [NNReal.coe_one]
    ring_nf

end ProbabilityTheory
