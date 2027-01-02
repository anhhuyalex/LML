/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Numerics.Interval.LogOneAddExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.LogCoshHalfLine

/-!
# A certificate for the entropy of a random sign observed in Gaussian noise

The entropy of a random sign that is observed at the signal-to-noise ratio `r` is
`S(r) = log 2 + 𝔼 log cosh (r + √r Z) - r`. At the points `r = (m / 16)²` with an integer `m` this
file reduces an upper bound to one comparison of dyadic numbers.

## Main results

* `ProbabilityTheory.log_two_add_integral_log_cosh_sub_le_of_ub_le`: the bound.
-/

public section

open MeasureTheory Real Inclusion Inclusion.IntervalDyadicReal

namespace ProbabilityTheory

/-- A bound for the entropy of a random sign at `r = (m / 16)²` from one comparison of dyadic
numbers. The quadrature uses `64` cells of length `1 / 16`. -/
theorem log_two_add_integral_log_cosh_sub_le_of_ub_le {m k : ℕ} {u : ℤ}
    (h : (logTwoMulCoshAverage invSqrtTwoPiExplicit (16 * m) (m ^ 2) 256 4 36 64).ub ≤
      ((Dyadic.ofIntWithPrec u k : Dyadic) : WithTop Dyadic)) :
    log 2 + ∫ z, log (cosh ((m / 16) ^ 2 + √((m / 16) ^ 2) * z)) ∂gaussianReal 0 1 - (m / 16) ^ 2 ≤
      u / 2 ^ k - (m / 16) ^ 2 := by
  have h1 := le_toReal_of_mem (integral_log_two_mul_cosh_mem invSqrtTwoPiExplicit_mem
    (by positivity : (0 : ℤ) ≤ 16 * m) (m ^ 2) 256 4 36 64) h
  rw [toReal_ofIntWithPrec] at h1
  refine sub_le_sub_right (le_trans (le_of_eq ?_) h1) _
  have hc := integrable_log_two_mul_cosh_mul_add_gaussianReal ((m : ℝ) / 16) ((m / 16) ^ 2)
  have hk : Integrable (fun z => log (cosh ((m : ℝ) / 16 * z + (m / 16) ^ 2)))
      (gaussianReal 0 1) :=
    (hc.sub (integrable_const (log 2))).congr (.of_forall fun z => by
      rw [Pi.sub_apply, log_two_mul_cosh, add_sub_cancel_left])
  have e (z : ℝ) : ((16 * m : ℤ) : ℝ) / (256 : ℕ) * z + ((m ^ 2 : ℤ) : ℝ) / (256 : ℕ) =
      m / 16 * z + (m / 16) ^ 2 := by
    push_cast
    ring
  simp_rw [e, log_two_mul_cosh]
  rw [integral_add (integrable_const _) hk, sqrt_sq (by positivity)]
  rw [integral_const, probReal_univ, one_smul]
  simp_rw [add_comm ((m / 16 : ℝ) ^ 2)]

end ProbabilityTheory
