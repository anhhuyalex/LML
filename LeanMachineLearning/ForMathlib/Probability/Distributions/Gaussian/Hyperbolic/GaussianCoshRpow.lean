/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Chi.Gaussian
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Fractional moments of the hyperbolic cosine of a Gaussian variable

For `0 ≤ m ≤ 1` the inequality `(a + b) ^ m ≤ a ^ m + b ^ m` gives
`𝔼 cosh(w G) ^ m ≤ 2 ^ (1 - m) exp(m² w² / 2)`. For large `w` this is much smaller than the bound
`exp(m w² / 2)` of Jensen's inequality.

## Main results

* `ProbabilityTheory.integral_cosh_rpow_gaussianReal_le`: the bound.
* `ProbabilityTheory.integral_cosh_rpow_gaussianReal_le_cdf`: a sharper bound for small `m w`, with
  the distribution function of `G`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {m : ℝ}

/-- **A bound of the moments by the distribution function:**
`𝔼 cosh(w G) ^ m ≤ 2 exp(m² w² / 2) Φ(m |w|)` for `0 ≤ m`. This is the exact value of
`𝔼 exp(m |w G|)`. -/
theorem integral_cosh_rpow_gaussianReal_le_cdf (hm : 0 ≤ m) (w : ℝ) :
    ∫ x, Real.cosh (w * x) ^ m ∂gaussianReal 0 1 ≤
      2 * Real.exp (m ^ 2 * w ^ 2 / 2) * cdf (gaussianReal 0 1) (m * |w|) := by
  have h := TauCeti.Probability.integral_exp_mul_abs_gaussianReal (m * |w|)
  rw [mul_pow, sq_abs] at h
  rw [← h]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (Real.cosh_pos _).le _)
    (integrable_exp_mul_abs_gaussianReal _) (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_assoc, ← abs_mul, mul_comm m, Real.exp_mul]
  exact Real.rpow_le_rpow (Real.cosh_pos _).le (Real.cosh_le_exp_abs _) hm

/-- **A bound of the moments of `cosh` of a Gaussian variable:**
`𝔼 cosh(w G) ^ m ≤ 2 ^ (1 - m) exp(m² w² / 2)` for `0 ≤ m ≤ 1`. -/
theorem integral_cosh_rpow_gaussianReal_le (hm : 0 ≤ m) (hm1 : m ≤ 1) (w : ℝ) :
    ∫ x, Real.cosh (w * x) ^ m ∂gaussianReal 0 1 ≤ 2 ^ (1 - m) * Real.exp (m ^ 2 * w ^ 2 / 2) := by
  have hi (s : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s
  have he (s : ℝ) : ∫ x, Real.exp (s * x) ∂gaussianReal 0 1 = Real.exp (s ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
    simpa [mgf] using h
  have hle (x : ℝ) : Real.cosh (w * x) ^ m ≤
      2 ^ (-m) * (Real.exp (m * w * x) + Real.exp (-(m * w) * x)) := by
    rw [Real.cosh_eq, Real.div_rpow (by positivity) two_pos.le, Real.rpow_neg two_pos.le,
      div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((Real.rpow_add_le_add_rpow (Real.exp_pos _).le
      (Real.exp_pos _).le hm hm1).trans_eq ?_) (by positivity)
    rw [← Real.exp_mul, ← Real.exp_mul]
    ring_nf
  calc _ ≤ ∫ x, 2 ^ (-m) * (Real.exp (m * w * x) + Real.exp (-(m * w) * x)) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (Real.cosh_pos _).le _)
          (((hi _).add (hi _)).const_mul _) (ae_of_all _ hle)
    _ = 2 ^ (-m) * 2 * Real.exp (m ^ 2 * w ^ 2 / 2) := by
        rw [integral_const_mul, integral_add (hi _) (hi _), he, he]
        ring_nf
    _ = _ := by
        rw [show (1 - m) = -m + 1 by ring, Real.rpow_add_one two_ne_zero]

end ProbabilityTheory
