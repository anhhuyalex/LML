/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Numerics.Interval.CdfMulLogCdf

/-!
# Certified bounds for the mean entropy of a label: points between `199 / 256` and `344 / 256`

The label is the sign of a Gaussian field, and `t` is the signal-to-noise ratio of the known part of
the field. The mean entropy of the label is `-2 𝔼 Φ(t Z) log Φ(t Z)`. Kernel computations in
dyadic interval arithmetic bound `𝔼 Φ(t Z) log Φ(t Z)` from above at several points `t`.

## Main results

* `ProbabilityTheory.integral_cdf_mul_log_cdf_le_table_left`: the bounds.
-/

public section

open MeasureTheory Real Inclusion Inclusion.IntervalDyadicReal

namespace ProbabilityTheory

/-- **Certified bounds for `𝔼 Φ(t Z) log Φ(t Z)`** at `t = p / 256`. For each entry
`(p, u, e, m, n)` of the table it is at most `u / 2²⁰`. The quadrature uses `n` cells of length
`2⁻ᵉ`, and the first one starts at `m / 2ᵉ`. -/
theorem integral_cdf_mul_log_cdf_le_table_left : ∀ x ∈ (
      [(199, -291281, 4, -64, 128), (247, -266597, 4, -64, 128), (277, -251993, 4, -63, 127),
       (298, -242268, 4, -59, 123), (314, -235156, 4, -56, 120), (326, -229995, 4, -54, 118),
       (336, -225807, 4, -52, 116), (344, -222532, 4, -51, 115)] :
        List (ℕ × ℤ × ℕ × ℤ × ℕ)),
    ∫ v, cdf (gaussianReal 0 1) (x.1 / 256 * v) *
      log (cdf (gaussianReal 0 1) (x.1 / 256 * v)) ∂gaussianReal 0 1 ≤ x.2.1 / 2 ^ 20 := by
  have h : ∀ x ∈ (
      [(199, -291281, 4, -64, 128), (247, -266597, 4, -64, 128), (277, -251993, 4, -63, 127),
       (298, -242268, 4, -59, 123), (314, -235156, 4, -56, 120), (326, -229995, 4, -54, 118),
       (336, -225807, 4, -52, 116), (344, -222532, 4, -51, 115)] :
        List (ℕ × ℤ × ℕ × ℤ × ℕ)),
      (gaussianQuadrature (cdfMulLogCdfCell invSqrtTwoPiExplicit x.1 256 x.2.2.1 44)
        invSqrtTwoPiExplicit x.2.2.1 44 x.2.2.2.1 x.2.2.2.2).2.ub ≤
          ((Dyadic.ofIntWithPrec x.2.1 20 : Dyadic) : WithTop Dyadic) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    -- One kernel computation for each entry, so that the memory is released in between.
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  exact fun x hx => by
    simpa using integral_cdf_mul_log_cdf_le invSqrtTwoPiExplicit_mem x.1 256 x.2.2.1 44 x.2.2.2.1
      x.2.2.2.2 (h x hx)

end ProbabilityTheory
