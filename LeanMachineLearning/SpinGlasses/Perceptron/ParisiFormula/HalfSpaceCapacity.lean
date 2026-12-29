/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintCapacity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HalfSpaceCapacityCriterion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HalfSpaceLogCdfCertificate
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HalfSpaceLogCoshCertificate
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# A certified capacity bound for the half-space with margin `0`

A solution of the half-space perceptron with margin `0` and the patterns `x₁, …, x_M` is a point `σ`
of the cube `{-1, 1}^N` with `σ · x_b ≥ 0` for every `b`. This file proves that for `M ≥ 0.8331 N`
independent patterns a solution exists with exponentially small probability. The patterns are
Gaussian, or have independent entries with mean `0`, variance `1` and a finite third moment, for
example random signs.

The conjectured capacity is `0.833078599…` (Krauth and Mézard, 1989). The bound follows from the
upper bound of the free energy by the Parisi formula, at a replica-symmetric parameter, and from a
certified numerical evaluation of the replica-symmetric value there. The evaluation is checked by
the kernel, see `HalfSpaceLogCdfCertificate.lean` and `HalfSpaceLogCoshCertificate.lean`.

## Main results

* `SpinGlasses.exists_forall_measureReal_exists_patternField_nonneg_le`: Gaussian patterns.
* `SpinGlasses.exists_forall_measureReal_exists_patternField_nonneg_le_of_moments`: general entries.

## References

* W. Krauth, M. Mézard, *Storage capacity of memory networks with binary couplings*, 1989.
* B. Huang, *Capacity threshold for the Ising perceptron*, 2024.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- **The replica-symmetric value of the half-space with margin `0` is negative at the density
`0.8331`,** at the overlap `s = 2329² / (2329² + 2048²)` and the field parameter `r` with
`s = 𝔼 tanh² (z √r)`. -/
theorem exists_halfSpace_zero_value_neg :
    ∃ r s : ℝ, 0 ≤ r ∧ s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 +
        0.8331 * ∫ z, Real.log ((gaussianReal 0 1).real {ξ | √s * z + √(1 - s) * ξ ∈ Ici 0})
          ∂gaussianReal 0 1 < 0 := by
  have hc : √((2329 / 2048) ^ 2 + 1 : ℝ) ^ 2 = 9618545 / 4194304 := by
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  refine exists_hardConstraint_value_neg_of_bounds (a := 2329 / 2048)
    (c := √((2329 / 2048) ^ 2 + 1)) (by norm_num) (by positivity)
    (Real.sq_sqrt (by positivity)).symm (by norm_num)
    (by simpa only [zero_mul, sub_zero] using integral_log_cdf_gaussianReal_mul_le)
    (by norm_num) (by norm_num) (by norm_num) integral_log_two_mul_cosh_mem_Icc_left
    integral_log_two_mul_cosh_mem_Icc_middle integral_log_two_mul_cosh_mem_Icc_right ?_ ?_ ?_ ?_ <;>
  rw [hc] <;> norm_num

/-- **A certified capacity bound for general patterns.** The entries of the patterns are independent
with mean `0`, variance `1` and third absolute moments at most `m`, for example random signs. For `M
≥ 0.8331 N` patterns, the probability that some point `σ` of the cube satisfies `σ · x_b ≥ 0` for
all patterns is at most `A exp (-N / A)`, with a constant `A` that does not depend on `N` and `M`.
-/
theorem exists_forall_measureReal_exists_patternField_nonneg_le_of_moments {m : ℝ}
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) :
    ∃ A > 0, ∀ N M : ℕ, 0.8331 * (N : ℝ) ≤ M →
      (Measure.pi fun b : Fin M => Measure.pi (μ N b)).real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, 0 ≤ patternField[N, σ, x b]} ≤ A * Real.exp (-(N / A)) :=
  exists_forall_measureReal_exists_le_patternField_le_of_moments h3 hm h1 h2 (by norm_num)
    exists_halfSpace_zero_value_neg

/-- **A certified capacity bound.** For `M ≥ 0.8331 N` independent Gaussian patterns, the
probability that some point `σ` of the cube `{-1, 1}^N` satisfies `σ · x_b ≥ 0` for all patterns
`x_b` is at most `A exp (-N / A)`, with a constant `A` that does not depend on `N` and `M`. -/
theorem exists_forall_measureReal_exists_patternField_nonneg_le :
    ∃ A > 0, ∀ N M : ℕ, 0.8331 * (N : ℝ) ≤ M → patternLaw[M, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ b, 0 ≤ patternField[N, σ, x b]} ≤ A * Real.exp (-(N / A)) :=
  exists_forall_measureReal_exists_patternField_nonneg_le_of_moments
    (μ := fun _ _ _ => gaussianReal 0 1)
    (fun _ _ _ => (memLp_id_gaussianReal 3).integrable_norm_pow three_ne_zero) (fun _ _ _ => le_rfl)
    (fun _ _ _ => integral_id_gaussianReal) fun _ _ _ => integral_sq_gaussianReal_zero_one

end SpinGlasses
