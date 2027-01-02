/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignEntropyCertificate

/-!
# Certified bounds for the entropy of a random sign: `r` between `(19 / 16)²` and `(30 / 16)²`

The entropy of a random sign that is observed at the signal-to-noise ratio `r` is
`S(r) = log 2 + 𝔼 log cosh (r + √r Z) - r`. Kernel computations in dyadic interval arithmetic
bound it from above at several points `r = (m / 16)²`.

## Main results

* `ProbabilityTheory.log_two_add_integral_log_cosh_sub_le_table_right`: the bounds.
-/

public section

open MeasureTheory Real Inclusion Inclusion.IntervalDyadicReal

namespace ProbabilityTheory

/-- **Certified bounds for the entropy of a random sign** observed at the signal-to-noise ratio
`r = (m / 16)²`. For each pair `(m, u)` of the table it is at most `u / 2²⁰ - r`. -/
theorem log_two_add_integral_log_cosh_sub_le_table_right : ∀ x ∈ (
      [(19, 1768125), (20, 1902097), (21, 2045593), (22, 2198685), (23, 2361418), (26, 2907586),
       (30, 3770081)] :
        List (ℕ × ℤ)),
    log 2 + ∫ z, log (cosh ((x.1 / 16) ^ 2 + √((x.1 / 16) ^ 2) * z)) ∂gaussianReal 0 1 -
      (x.1 / 16) ^ 2 ≤ x.2 / 2 ^ 20 - (x.1 / 16) ^ 2 := by
  have h : ∀ x ∈ (
      [(19, 1768125), (20, 1902097), (21, 2045593), (22, 2198685), (23, 2361418), (26, 2907586),
       (30, 3770081)] :
        List (ℕ × ℤ)),
      (logTwoMulCoshAverage invSqrtTwoPiExplicit (16 * x.1) (x.1 ^ 2) 256 4 36 64).ub ≤
        ((Dyadic.ofIntWithPrec x.2 20 : Dyadic) : WithTop Dyadic) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    -- One kernel computation for each entry, so that the memory is released in between.
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  exact fun x hx => log_two_add_integral_log_cosh_sub_le_of_ub_le (h x hx)

end ProbabilityTheory
