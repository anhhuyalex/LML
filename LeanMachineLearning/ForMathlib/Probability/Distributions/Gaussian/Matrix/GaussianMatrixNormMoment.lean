/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MatrixNormMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.OperatorNormMoment

/-!
# Moments of the operator norm of a Gaussian matrix

These are the Gaussian cases of the bounds for random operators and matrices with sub-Gaussian
bilinear forms in `OperatorNormMoment.lean` and `MatrixNormMoment.lean`.

* `ProbabilityTheory.integral_opNorm_apply_stdGaussian_le`: the mean norm of a linear image of a
  standard Gaussian vector in a space of operators.
* `ProbabilityTheory.integral_l2_opNorm_sq_pow_gaussian_le`: `𝔼 ‖G‖ ^ (2 k)` is at most a constant,
  depending on `k`, times `1 + (m + n) ^ k` for a standard Gaussian `m × n` matrix.
* `ProbabilityTheory.integrable_and_integral_l2_opNorm_gaussian_le`: `𝔼 ‖G‖ ≤ 16 √(1 + m + n)`.
-/

public section

open MeasureTheory Module Matrix
open scoped NNReal RealInnerProductSpace Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- **The mean norm of a linear image of a Gaussian vector.** For a linear map `A` from a Euclidean
space to the operators from `F` to `G`, and a standard Gaussian vector `Z`, the mean of `‖A Z‖` is
at most `16 ‖A‖ √(1 + dim F + dim G)`. This applies to symmetric, Hermitian and structured Gaussian
matrices. -/
theorem integral_opNorm_apply_stdGaussian_le {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] (A : E →L[ℝ] F →L[ℝ] G) :
    ∫ z, ‖A z‖ ∂stdGaussian E ≤ 16 * ‖A‖ * √(1 + finrank ℝ F + finrank ℝ G) := by
  have hcont : Continuous fun z => ‖A z‖ := by fun_prop
  have h := (memLp_and_integral_opNorm_le_of_hasSubgaussianMGF (P := stdGaussian E) (G := A)
    (c := (‖A‖ ^ 2).toNNReal) hcont.aestronglyMeasurable fun x y hx hy => ?_).2.2
  · rwa [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg A)] at h
  let L : StrongDual ℝ E := (innerSL ℝ y).comp ((ContinuousLinearMap.apply ℝ G x).comp A)
  have hL : ‖L‖ ≤ ‖A‖ := L.opNorm_le_bound (norm_nonneg A) fun z => by
    refine (norm_inner_le_norm y (A z x)).trans ?_
    calc ‖y‖ * ‖A z x‖ ≤ 1 * (‖A‖ * ‖z‖ * 1) := by
          gcongr
          exact (A z).le_of_opNorm_le_of_le (A.le_opNorm z) hx
      _ = ‖A‖ * ‖z‖ := by ring
  have h0 := integral_strongDual_stdGaussian L
  refine HasGaussianLaw.hasSubgaussianMGF_of_integral_sq_le (Z := L)
    (IsGaussian.hasGaussianLaw_id.map L) h0 ?_
  rw [← variance_of_integral_eq_zero L.continuous.aemeasurable h0, variance_dual_stdGaussian]
  exact pow_le_pow_left₀ (norm_nonneg _) hL 2

/-- **Moments of the operator norm of a standard Gaussian matrix:** `𝔼 (‖G‖² / 64) ^ k` is at most
`2 ^ k (k ^ k + (1 + 2 (n + m)) ^ k)` for a matrix with `m` rows and `n` columns. -/
theorem integral_l2_opNorm_sq_pow_gaussian_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (k : ℕ) :
    Integrable (fun g : κ → ι → ℝ => (1 / 64 * ‖Matrix.of g‖ ^ 2) ^ k)
        (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ g : κ → ι → ℝ, (1 / 64 * ‖Matrix.of g‖ ^ 2) ^ k
          ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ k) := by
  have h := integral_l2_opNorm_sq_div_pow_le_of_hasSubgaussianMGF (c := 1) (A := Matrix.of)
    (P := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (fun a i => (by fun_prop : Measurable fun g : κ → ι → ℝ => g a i).aemeasurable)
    (fun x y hx hy => hasSubgaussianMGF_inner_toEuclideanLin_gaussian hx hy) k
  simpa only [NNReal.coe_one, mul_one, div_eq_inv_mul, one_div] using h

/-- **The mean operator norm of a standard Gaussian matrix** with `m` rows and `n` columns is at
most `16 √(1 + n + m)`. -/
theorem integrable_and_integral_l2_opNorm_gaussian_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] :
    Integrable (fun g : κ → ι → ℝ => ‖Matrix.of g‖)
        (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ g : κ → ι → ℝ, ‖Matrix.of g‖
          ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ≤
        16 * √(1 + Fintype.card ι + Fintype.card κ) := by
  have h := memLp_and_integral_l2_opNorm_le_of_hasSubgaussianMGF (c := 1) (A := Matrix.of)
    (P := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (fun a i => (by fun_prop : Measurable fun g : κ → ι → ℝ => g a i).aemeasurable)
    fun x y hx hy => hasSubgaussianMGF_inner_toEuclideanLin_gaussian hx hy
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one] at h
  exact ⟨h.1.integrable one_le_two, h.2.2⟩

end ProbabilityTheory
