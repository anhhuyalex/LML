/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintCapacity
import LeanMachineLearning.ForMathlib.Numerics.Interval.LogGaussianCdf
import LeanMachineLearning.ForMathlib.Numerics.Interval.LogOneAddExp
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HalfSpaceCapacityCriterion
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy

/-!
# A certified capacity bound for the half-space with margin `1 / 20`

For `M ≥ 0.7812 N` independent patterns `x₁, …, x_M` whose entries are independent with mean `0`,
variance `1` and third absolute moments at most `m`, a point `σ` of the cube `{-1, 1}^N` with `σ ·
x_b ≥ 1 / 20` for every `b` exists with exponentially small probability. The proof is the one of
`HalfSpaceCapacity.lean`, with a coarser certificate (cells of length `1 / 16`). The numerical value
of the replica-symmetric threshold is `0.7810743…`. The parameters come from a numerical search,
which is not part of the proof; the kernel checks the certificate (`decide +kernel`).

## Main results

* `SpinGlasses.exists_forall_measureReal_exists_patternField_one_div_twenty_le`:
  the capacity bound.
-/

public section

open MeasureTheory ProbabilityTheory Set Inclusion Inclusion.IntervalDyadicReal

namespace SpinGlasses

/-- The certified average of `log Φ (a z - κ c)` for the margin `κ = 1 / 20`. -/
private theorem integral_log_cdf_gaussianReal_one_div_twenty_le :
    ∫ z, Real.log (cdf (gaussianReal 0 1) (1593 / 1376 * z - 1 / 20 * (2105 / 1376)))
      ∂gaussianReal 0 1 ≤ -(5041994068 / 2 ^ 32) := by
  have h := integral_log_cdf_le_of_logGaussianCDFBound invSqrtTwoPiExplicit_mem 31860 (-2105)
    27520 4 50 (-64) 112 (k := 32) (u := -5041994068) (by decide +kernel)
  convert h using 1
  · refine integral_congr_ae (.of_forall fun z => ?_)
    ring_nf
  · norm_num

/-- The certified average of `log (2 cosh (b z))` for `b = 3343 / 2048`. -/
private theorem integral_log_two_mul_cosh_one_div_twenty_left :
    ∫ z, Real.log (2 * Real.cosh (3343 / 2048 * z)) ∂gaussianReal 0 1 ∈
      Icc (6382991810 / 2 ^ 32 : ℝ) (6383106108 / 2 ^ 32) := by
  simpa using integral_log_two_mul_cosh_mem_Icc invSqrtTwoPiExplicit_mem (p := 3343) (by norm_num)
    2048 4 50 48 (k := 32) (l := 6382991810) (u := 6383106108) (by decide +kernel)

/-- The certified average of `log (2 cosh (b z))` for `b = 3373 / 2048`. -/
private theorem integral_log_two_mul_cosh_one_div_twenty_middle :
    ∫ z, Real.log (2 * Real.cosh (3373 / 2048 * z)) ∂gaussianReal 0 1 ∈
      Icc (6427228813 / 2 ^ 32 : ℝ) (6427345403 / 2 ^ 32) := by
  simpa using integral_log_two_mul_cosh_mem_Icc invSqrtTwoPiExplicit_mem (p := 3373) (by norm_num)
    2048 4 50 48 (k := 32) (l := 6427228813) (u := 6427345403) (by decide +kernel)

/-- The certified average of `log (2 cosh (b z))` for `b = 3403 / 2048`. -/
private theorem integral_log_two_mul_cosh_one_div_twenty_right :
    ∫ z, Real.log (2 * Real.cosh (3403 / 2048 * z)) ∂gaussianReal 0 1 ∈
      Icc (6471549444 / 2 ^ 32 : ℝ) (6471668353 / 2 ^ 32) := by
  simpa using integral_log_two_mul_cosh_mem_Icc invSqrtTwoPiExplicit_mem (p := 3403) (by norm_num)
    2048 4 50 48 (k := 32) (l := 6471549444) (u := 6471668353) (by decide +kernel)

/-- **The replica-symmetric value of the half-space with margin `1 / 20` is negative at the density
`0.7812`,** for some field parameter `r` and `s = 𝔼 tanh² (z √r)`. -/
theorem exists_halfSpace_one_div_twenty_value_neg :
    ∃ r s : ℝ, 0 ≤ r ∧ s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 +
        0.7812 * ∫ z, Real.log ((gaussianReal 0 1).real
          {ξ | √s * z + √(1 - s) * ξ ∈ Ici (1 / 20)}) ∂gaussianReal 0 1 < 0 := by
  refine exists_hardConstraint_value_neg_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) integral_log_cdf_gaussianReal_one_div_twenty_le (by norm_num) (by norm_num)
    (by norm_num) integral_log_two_mul_cosh_one_div_twenty_left
    integral_log_two_mul_cosh_one_div_twenty_middle integral_log_two_mul_cosh_one_div_twenty_right
    ?_ ?_ ?_ ?_ <;> norm_num

/-- **A certified capacity bound for the margin `1 / 20`.** The entries of the patterns are
independent with mean `0`, variance `1` and third absolute moments at most `m`, for example Gaussian
or random signs. For `M ≥ 0.7812 N` patterns, the probability that some point `σ` of the cube
satisfies `σ · x_b ≥ 1 / 20` for all patterns is at most `A exp (-N / A)`, with a constant `A` that
does not depend on `N` and `M`. -/
theorem exists_forall_measureReal_exists_patternField_one_div_twenty_le {m : ℝ}
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) :
    ∃ A > 0, ∀ N M : ℕ, 0.7812 * (N : ℝ) ≤ M →
      (Measure.pi fun b : Fin M => Measure.pi (μ N b)).real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, 1 / 20 ≤ patternField[N, σ, x b]} ≤
          A * Real.exp (-(N / A)) :=
  exists_forall_measureReal_exists_le_patternField_le_of_moments h3 hm h1 h2 (by norm_num)
    exists_halfSpace_one_div_twenty_value_neg

end SpinGlasses
