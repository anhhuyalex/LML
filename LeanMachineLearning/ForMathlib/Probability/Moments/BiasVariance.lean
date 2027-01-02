/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.Covariance.Basic
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDotProduct
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2

/-!
# The bias-variance decomposition

The mean squared distance of a square-integrable random vector to a fixed point is the squared
distance of its mean to the point plus the mean squared distance to its mean. For a linear image
`M X` of a random vector `X` with covariance matrix `Σ` the second term is `tr (M Σ Mᵀ)`.

Tau Ceti has the case `M = 1`, for the law of the vector, in
`TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix`.

## Main results

* `MeasureTheory.integral_norm_const_sub_sq`: the decomposition in a Hilbert space.
* `ProbabilityTheory.integral_sq_mulVec_sub_integral`: `E |M (X - E X)|² = tr (M Σ Mᵀ)`.
* `ProbabilityTheory.integral_sq_sub_mulVec`: `E |θ - M X|² = |θ - M E X|² + tr (M Σ Mᵀ)`.
-/

public section

open MeasureTheory Matrix
open scoped RealInnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The bias-variance decomposition** in a Hilbert space:
`E ‖c - X‖² = ‖c - E X‖² + E ‖X - E X‖²` for a square-integrable random vector `X`. -/
theorem MeasureTheory.integral_norm_const_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Ω → E} (hX : MemLp X 2 P) (c : E) :
    ∫ ω, ‖c - X ω‖ ^ 2 ∂P =
      ‖c - ∫ ω, X ω ∂P‖ ^ 2 + ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P := by
  have h := TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp (m := ⊥) bot_le
    (f := fun _ => c) aestronglyMeasurable_const (memLp_const c) hX
  simp only [condExp_bot, integral_const, probReal_univ, one_smul] at h
  simpa only [norm_sub_rev (∫ ω, X ω ∂P)] using h

namespace ProbabilityTheory

variable {ι α : Type*} [Fintype ι] [Fintype α] {X : Ω → EuclideanSpace ℝ ι}

/-- **The variance of a linear image of a random vector:** `E |M (X - E X)|² = tr (M Σ Mᵀ)`, where
`Σ` is the covariance matrix of the square-integrable vector `X`. -/
theorem integral_sq_mulVec_sub_integral (M : Matrix α ι ℝ) (hX : MemLp X 2 P) :
    ∫ ω, (M *ᵥ (X ω - ∫ ω', X ω' ∂P).ofLp) ⬝ᵥ (M *ᵥ (X ω - ∫ ω', X ω' ∂P).ofLp) ∂P =
      (M * TauCeti.covMatrix (P.map X) * Mᵀ).trace := by
  classical
  have e (v : EuclideanSpace ℝ ι) :
      (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) = ⟪(Mᵀ * M).toEuclideanLin v, v⟫ := by
    rw [EuclideanSpace.real_inner_eq_dotProduct]
    change _ = ((Mᵀ * M) *ᵥ v.ofLp) ⬝ᵥ v.ofLp
    rw [← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]
  simp only [e]
  rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hX,
    trace_mul_comm _ Mᵀ, Matrix.mul_assoc]

/-- **Bias and variance of a linear image of a random vector:**
`E |θ - M X|² = |θ - M E X|² + tr (M Σ Mᵀ)`, where `Σ` is the covariance matrix of the
square-integrable vector `X`. -/
theorem integral_sq_sub_mulVec (M : Matrix α ι ℝ) (θ : α → ℝ) (hX : MemLp X 2 P) :
    ∫ ω, (θ - M *ᵥ (X ω).ofLp) ⬝ᵥ (θ - M *ᵥ (X ω).ofLp) ∂P =
      (θ - M *ᵥ (∫ ω, X ω ∂P).ofLp) ⬝ᵥ (θ - M *ᵥ (∫ ω, X ω ∂P).ofLp) +
        (M * TauCeti.covMatrix (P.map X) * Mᵀ).trace := by
  classical
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ α := M.toEuclideanLin.toContinuousLinearMap
  have hL (v : EuclideanSpace ℝ ι) : L v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl
  have hn (v : α → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_inner_eq_dotProduct]
  have h := integral_norm_const_sub_sq (L.comp_memLp' hX) (WithLp.toLp 2 θ)
  simp only [Function.comp_apply] at h
  rw [L.integral_comp_comm (hX.integrable one_le_two)] at h
  simp only [hL, ← WithLp.toLp_sub, hn] at h
  rw [h, ← integral_sq_mulVec_sub_integral M hX]
  simp only [WithLp.ofLp_sub, mulVec_sub]

end ProbabilityTheory
