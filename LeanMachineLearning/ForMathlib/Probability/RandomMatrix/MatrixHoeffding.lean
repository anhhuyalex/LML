/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Concentration.BoundedWeakVariance
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.IndependentSumSecondMoment
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The matrix Hoeffding inequality

Let `X i` be independent centered random Hermitian `d × d` matrices, let `A i` be fixed matrices
with `X i² ≤ A i²`, and let `σ² = ‖∑ i, A i²‖`. Then `Z = ‖∑ i, X i‖` has mean at most
`2 σ √(2 log (2 d))` and variance at most `2 σ²`, and it exceeds its mean by `t` with probability at
most `exp (-t² / (4 σ²))`.

## Main results

* `ProbabilityTheory.matrix_hoeffding`: the three bounds.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.31.
-/

public section

open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
  {μ : ι → Measure (Matrix n n ℂ)} [∀ i, IsProbabilityMeasure (μ i)] {A : ι → Matrix n n ℂ}

/-- **The matrix Hoeffding inequality** (Boucheron, Lugosi and Massart, Exercise 13.31, corrected).
Let `x i` be independent centered random Hermitian `d × d` matrices with `x i² ≤ A i²` almost
surely, and let `σ² = ‖∑ i, A i²‖`. For `Z = ‖∑ i, x i‖`, `𝔼 Z ≤ 2 √(2 σ² log (2 d))`, `Var Z ≤
2 σ²`, and `P (Z ≥ 𝔼 Z + t) ≤ exp (-t² / (4 σ²))` for `t ≥ 0`. In the book, the first bound has
`log d`, the second has `σ²`, and `σ²` is missing in the third. -/
theorem matrix_hoeffding (hH : ∀ i, ∀ᵐ y ∂μ i, y.IsHermitian) (h0 : ∀ i, ∫ y, y ∂μ i = 0)
    (hA : ∀ i, ∀ᵐ y ∂μ i, y * y ≤ A i * A i) :
    ∫ x, ‖∑ i, x i‖ ∂Measure.pi μ ≤
        2 * √(2 * ‖∑ i, A i * A i‖ * Real.log (2 * Fintype.card n)) ∧
      Var[fun x ↦ ‖∑ i, x i‖; Measure.pi μ] ≤ 2 * ‖∑ i, A i * A i‖ ∧
      ∀ t, 0 ≤ t → (Measure.pi μ).real {x | ∫ y, ‖∑ i, y i‖ ∂Measure.pi μ + t ≤ ‖∑ i, x i‖} ≤
        Real.exp (-(t ^ 2 / (4 * ‖∑ i, A i * A i‖))) := by
  have hs : ∀ᵐ x ∂Measure.pi μ, ‖∑ i, star (x i) * x i‖ ≤ ‖∑ i, A i * A i‖ := by
    filter_upwards [Measure.ae_pi_of_ae hH, Measure.ae_pi_of_ae hA] with x hx hxA
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ ?_)
      (Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg (x i))
    rw [(hx i).isSelfAdjoint.star_eq]
    exact hxA i
  refine ⟨integral_norm_sum_matrix_pi_le μ hH h0 ?_,
    variance_norm_sum_pi_le_of_norm_sum_star_mul_self_le h0 hs, fun t ht ↦
      measureReal_integral_add_le_norm_sum_pi_le_of_norm_sum_star_mul_self_le h0 hs ht⟩
  filter_upwards [hs, Measure.ae_pi_of_ae hH] with x hx hxH
  simpa only [(hxH _).isSelfAdjoint.star_eq] using hx

end ProbabilityTheory
