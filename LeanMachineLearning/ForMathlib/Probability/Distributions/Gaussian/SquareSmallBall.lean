/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Probability.Distributions.Gaussian.SmallBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small ball bound for the square of a Gaussian

## Main results

* `ProbabilityTheory.measureReal_gaussianReal_sq_le_le_rpow`: `P (g² ≤ t) ≤ (t / v) ^ (1 / 2)`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **The square of a centered Gaussian satisfies a small ball bound of exponent `1 / 2`**, as
used for negative moments of sample means of squares
(`integrable_rpow_neg_mean_pi_of_measureReal_le`). -/
theorem measureReal_gaussianReal_sq_le_le_rpow {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | x ^ 2 ≤ t} ≤ (t / v) ^ (1 / 2 : ℝ) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have e : {x : ℝ | x ^ 2 ≤ t} = Set.Icc (-√t) (√t) := by
    ext x
    exact Real.sq_le ht
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.Probability.gaussianReal_Icc_neg_le 0 hv √t)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [e, ← Real.sqrt_eq_rpow, measureReal_def]
  refine h.trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hv']
  have := mul_le_mul_of_nonneg_right (Real.two_le_pi) (mul_nonneg ht hv'.le)
  linear_combination this

end ProbabilityTheory
