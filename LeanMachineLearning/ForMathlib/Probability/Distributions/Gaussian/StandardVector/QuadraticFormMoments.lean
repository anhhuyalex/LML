/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Moments of quadratic forms and norms of Gaussian vectors

Let `g` be a vector of independent standard Gaussian variables. The quadratic form `gᵀ C g` of any
matrix `C` has mean `tr C` and variance `‖C + Cᵀ‖_F² / 2`. The norm of a linear image `A g` has
second moment `‖A‖_F²`, and its fourth moment is at most three times the square of the second.

## Main results

* `MeasureTheory.integral_sq_sum_sq_le`: a comparison of the fourth and second moments of real
  variables passes to the Euclidean norm of a vector of such variables, without independence.
* `ProbabilityTheory.integral_norm_pow_four_apply_stdGaussian_le`: `E ‖A Z‖⁴ ≤ 3 (E ‖A Z‖²)²`.
* `ProbabilityTheory.integral_norm_sq_toEuclideanCLM_stdGaussian`: `E ‖S Z‖² = ‖S‖_F²`.
* `ProbabilityTheory.integral_quadForm_pi_gaussianReal`: the mean of `gᵀ C g`.
* `ProbabilityTheory.variance_quadForm_pi_gaussianReal`: the variance of `gᵀ C g`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace

/-- **Fourth moments of Euclidean norms.** If `E Yᵢ⁴ ≤ c (E Yᵢ²)²` for every `i`, then
`E (∑ Yᵢ²)² ≤ c (∑ E Yᵢ²)²`. The variables `Yᵢ` need not be independent. -/
theorem MeasureTheory.integral_sq_sum_sq_le {Ω ι : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Finset ι} {Y : ι → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hY : ∀ i ∈ s, MemLp (fun ω => Y i ω ^ 2) 2 P)
    (h : ∀ i ∈ s, ∫ ω, Y i ω ^ 4 ∂P ≤ c * (∫ ω, Y i ω ^ 2 ∂P) ^ 2) :
    ∫ ω, (∑ i ∈ s, Y i ω ^ 2) ^ 2 ∂P ≤ c * (∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P) ^ 2 := by
  have h0 (i : ι) : 0 ≤ ∫ ω, Y i ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h4 (i : ι) (hi : i ∈ s) : ∫ ω, (Y i ω ^ 2) ^ 2 ∂P ≤ (√c * ∫ ω, Y i ω ^ 2 ∂P) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hc, ← pow_mul] using h i hi
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun ω => Y i ω ^ 2 * Y j ω ^ 2) P := (hY i hi).integrable_mul (hY j hj)
  simp only [sq (∑ i ∈ s, _), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ (hint i hi)]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_finsetSum _ (hint i hi)]
  refine Finset.sum_le_sum fun j hj => ?_
  refine (le_abs_self _).trans ((abs_integral_mul_le_of_integral_sq_le (hY i hi) (hY j hj)
    (by have := h0 i; positivity) (by have := h0 j; positivity) (h4 i hi) (h4 j hj)).trans_eq ?_)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]

namespace ProbabilityTheory

/-- **The fourth moment of the norm of a Gaussian vector** is at most three times the square of its
second moment. -/
theorem integral_norm_pow_four_apply_stdGaussian_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) :
    ∫ z, ‖A z‖ ^ 4 ∂stdGaussian E ≤ 3 * (∫ z, ‖A z‖ ^ 2 ∂stdGaussian E) ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  have hA (z : E) : ‖A z‖ ^ 2 = ∑ i, ⟪ContinuousLinearMap.adjoint A (b i), z⟫ ^ 2 := by
    simp only [ContinuousLinearMap.adjoint_inner_left, b.sum_sq_inner_right]
  have hm (a : E) : ∫ z, ⟪a, z⟫ ^ 4 ∂stdGaussian E = 3 * (∫ z, ⟪a, z⟫ ^ 2 ∂stdGaussian E) ^ 2 := by
    rw [integral_inner_pow_stdGaussian, integral_inner_pow_stdGaussian,
      integral_pow_four_gaussianReal_zero_one, integral_sq_gaussianReal_zero_one]
    ring
  have hL (a : E) : MemLp (fun z => ⟪a, z⟫ ^ 2) 2 (stdGaussian E) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa only [← pow_mul] using integrable_inner_pow_stdGaussian a 4
  have h := integral_sq_sum_sq_le (s := Finset.univ) zero_le_three (fun i _ => hL _)
    fun i _ => (hm (ContinuousLinearMap.adjoint A (b i))).le
  rw [← integral_finsetSum _ fun i _ => integrable_inner_pow_stdGaussian _ 2] at h
  simpa only [← hA, ← pow_mul] using h

variable {ι : Type*} [Fintype ι]

/-- The mean of a Gaussian quadratic form is the trace of its matrix. -/
theorem integral_quadForm_pi_gaussianReal (C : Matrix ι ι ℝ) :
    ∫ x : ι → ℝ, x ⬝ᵥ C *ᵥ x ∂(Measure.pi fun _ => gaussianReal 0 1) = C.trace := by
  rw [← integral_quadForm_eq_trace_pi (ν := fun _ => gaussianReal 0 1)
    (fun _ => integral_id_gaussianReal) (fun _ => integral_sq_gaussianReal_zero_one)
    (fun _ => memLp_id_gaussianReal 2) C]
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]

variable [DecidableEq ι]

/-- The mean square of the norm of `S Z` is the square of the Frobenius norm of `S`. -/
theorem integral_norm_sq_toEuclideanCLM_stdGaussian (S : Matrix ι ι ℝ) :
    ∫ z, ‖toEuclideanCLM (𝕜 := ℝ) S z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (open scoped Norms.Frobenius in ‖S‖) ^ 2 := by
  have h (z : EuclideanSpace ℝ ι) : ‖toEuclideanCLM (𝕜 := ℝ) S z‖ ^ 2 =
      ∑ i, ⟪WithLp.toLp 2 (S i), z⟫ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  simp only [h]
  rw [integral_finsetSum _ fun i _ => integrable_inner_pow_stdGaussian _ 2]
  simp only [integral_inner_pow_stdGaussian, integral_sq_gaussianReal_zero_one, mul_one]
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [EuclideanSpace.norm_sq_eq]

/-- **The variance of a Gaussian quadratic form** with matrix `C` is half the square of the
Frobenius norm of `C + Cᵀ`. -/
theorem variance_quadForm_pi_gaussianReal (C : Matrix ι ι ℝ) :
    Var[fun x : ι → ℝ => x ⬝ᵥ C *ᵥ x; Measure.pi fun _ => gaussianReal 0 1] =
      (open scoped Norms.Frobenius in ‖C + Cᵀ‖) ^ 2 / 2 := by
  have hS : (C + Cᵀ).IsHermitian := isHermitian_add_transpose_self C
  have hf (x : ι → ℝ) : x ⬝ᵥ C *ᵥ x = 1 / 2 * (x ⬝ᵥ (C + Cᵀ) *ᵥ x) := by
    have h : x ⬝ᵥ Cᵀ *ᵥ x = x ⬝ᵥ C *ᵥ x := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [add_mulVec, dotProduct_add, h]
    ring
  have hP := TauCeti.Probability.measurePreserving_ofLp_stdGaussian (ι := ι)
  have hV := TauCeti.Probability.variance_inner_toEuclideanLin_stdGaussian hS
  have hF : ((C + Cᵀ) ^ 2).trace = (open scoped Norms.Frobenius in ‖C + Cᵀ‖) ^ 2 := by
    open scoped Norms.Frobenius in
    have := frobenius_norm_sq_eq_trace (C + Cᵀ)
    rw [hS.eq, ← sq] at this
    exact this.symm
  simp only [hf]
  rw [variance_const_mul, ← hP.map_eq, variance_map (by fun_prop) hP.aemeasurable]
  have hq : (fun x : ι → ℝ => x ⬝ᵥ (C + Cᵀ) *ᵥ x) ∘ WithLp.ofLp =
      fun u : EuclideanSpace ℝ ι => ⟪u, (C + Cᵀ).toEuclideanLin u⟫ :=
    funext fun u => (inner_toEuclideanCLM (C + Cᵀ) u u).symm
  rw [hq, hV, hF]
  ring

end ProbabilityTheory
