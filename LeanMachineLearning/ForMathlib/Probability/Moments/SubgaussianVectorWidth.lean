/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.Moments.SubGaussian.Vector
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Moments.LipschitzProcess

/-!
# The width of a set for a sub-Gaussian vector

For a sub-Gaussian vector `x` of a finite-dimensional Euclidean space `E` the inner products
`⟪u, x⟫`, `u ∈ A`, form a sub-Gaussian process which is Lipschitz with constant `‖x‖`, and
`𝔼 ‖x‖ ≤ √(dim E)`. So its expected supremum obeys a chaining bound in which the entropy integral
starts at any radius `δ`. The coordinates of `x` need not be independent.

## Main results

* `TauCeti.IsSubgaussianVector.lintegral_enorm_le`: `𝔼 ‖x‖ ≤ √(c dim E)`.
* `ProbabilityTheory.expectedSup_inner_le_of_isSubgaussianVector`: the chaining bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 5.31.
-/

public section

open MeasureTheory Module Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : Ω → E} {c : ℝ≥0}

/-- The mean norm of a sub-Gaussian vector with variance proxy `c` is at most `√(c dim E)`. -/
theorem TauCeti.IsSubgaussianVector.lintegral_enorm_le (h : IsSubgaussianVector x c μ) :
    ∫⁻ ω, ‖x ω‖ₑ ∂μ ≤ ENNReal.ofReal √(finrank ℝ E * c) := by
  set b := stdOrthonormalBasis ℝ E
  have hx (i) : ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪b i, x ω⟫) c μ := by
    simpa [b.nnNorm_eq_one] using h.hasSubgaussianMGF_inner (b i)
  have hnorm (ω : Ω) : ‖x ω‖ ^ 2 = ∑ i, ⟪b i, x ω⟫ ^ 2 := by
    simpa [sq_abs] using (b.sum_sq_norm_inner_right (x ω)).symm
  have hi (i) : Integrable (fun ω ↦ ⟪b i, x ω⟫ ^ 2) μ := ((hx i).memLp 2).integrable_sq
  have hint : Integrable (fun ω ↦ ‖x ω‖ ^ 2) μ := by
    simp only [hnorm]
    exact integrable_finsetSum _ fun i _ ↦ hi i
  have hsq : ∫ ω, ‖x ω‖ ^ 2 ∂μ ≤ finrank ℝ E * c := by
    simp only [hnorm]
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine (Finset.sum_le_sum fun i _ ↦ (hx i).integral_sq_le).trans_eq ?_
    simp
  have hsqrt := integral_sqrt_le_sqrt_integral_of_integrable hint
    (ae_of_all _ fun ω ↦ sq_nonneg _)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  rw [← ofReal_integral_norm_eq_lintegral_eNorm h.integrable]
  exact ENNReal.ofReal_le_ofReal (hsqrt.trans (Real.sqrt_le_sqrt hsq))

namespace ProbabilityTheory

/-- **Chaining for the inner products with a sub-Gaussian vector** `x` with variance proxy `1`:
`𝔼 sup_{u ∈ A} ⟪u, x⟫ ≤ 2 δ √(dim E) + 9 ∫_δ^∞ √(log N(ε)) dε` for every `δ`, where `N(ε)` is the
external covering number of `A`. -/
theorem expectedSup_inner_le_of_isSubgaussianVector (h : TauCeti.IsSubgaussianVector x 1 μ)
    (A : Set E) (δ : ℝ≥0) :
    expectedSup (fun u ω ↦ ⟪u, x ω⟫) μ A ≤ 2 * δ * ENNReal.ofReal √(finrank ℝ E) +
      9 * ∫⁻ ε in Ioi (δ : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  have hE := h.lintegral_enorm_le
  rw [NNReal.coe_one, mul_one] at hE
  refine (expectedSup_le_mul_lintegral_add_lintegral_sqrt_log (C := fun ω ↦ ‖x ω‖ₑ)
    (fun t u ↦ ?_) (fun t ↦ (h.hasSubgaussianMGF_inner t).integral_eq_zero)
    (fun t u ↦ ae_of_all _ fun ω ↦ ?_) A δ).trans
    (add_le_add_left (mul_le_mul_right hE _) _)
  · simpa only [← inner_sub_left, nnDist_eq_nnNorm, one_mul] using
      h.hasSubgaussianMGF_inner (t - u)
  · rw [← inner_sub_left, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    rw [coe_nnDist, dist_eq_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((real_inner_le_norm _ _).trans_eq (mul_comm _ _))

end ProbabilityTheory
