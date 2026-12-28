/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Second moments of the ridge estimator with a Gaussian field

In the asymptotic description of ridge regression on the Gaussian covariate model, the estimator is
`a ξ = R (m c + √q S ξ)`, where `ξ` is a standard Gaussian vector, `Ω = S²` is the covariance of
the features, `R = (λ + v Ω)⁻¹` is the resolvent and `c` is the projected target `Φ θ`. This file
computes the three order parameters of this estimator.

## Main results

* `LeanMachineLearning.integral_order_parameters_ridge_stdGaussian`: the self-overlap, the overlap
  with the target and the divergence of `a`.

## References

* B. Loureiro, C. Gerbelot, H. Cui, S. Goldt, F. Krzakala, M. Mézard, L. Zdeborová, *Learning
  curves of generic features maps for realistic datasets with a teacher-student model*, 2021:
  the Gaussian covariate model; Corollary 2.5.1 of B. Loureiro, *HDR thesis*.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap

namespace LeanMachineLearning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The order parameters of the ridge estimator** `a ξ = R (m c + √q S ξ)`, where `S` and `R`
are commuting self-adjoint maps and `Ω = S²`:

* `𝔼 ‖S a‖² = m² ‖S R c‖² + q tr ((R Ω)²)`,
* `𝔼 ⟪a, c⟫ = m ⟪R c, c⟫`,
* `𝔼 ⟪S a, ξ⟫ = √q tr (R Ω)`. -/
theorem integral_order_parameters_ridge_stdGaussian {S R : E →L[ℝ] E} (hS : IsSelfAdjoint S)
    (hR : IsSelfAdjoint R) (h : Commute R S) (c : E) (m : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    let a := fun ξ : E => R (m • c + √q • S ξ)
    (∫ ξ, ‖S (a ξ)‖ ^ 2 ∂(stdGaussian E) = m ^ 2 * ‖S (R c)‖ ^ 2 +
        q * LinearMap.trace ℝ E ((R * (S * S)) * (R * (S * S)) : E →L[ℝ] E)) ∧
      ∫ ξ, inner ℝ (a ξ) c ∂(stdGaussian E) = m * inner ℝ (R c) c ∧
      ∫ ξ, inner ℝ (S (a ξ)) ξ ∂(stdGaussian E) =
        √q * LinearMap.trace ℝ E (R * (S * S) : E →L[ℝ] E) := by
  intro a
  set B := R * (S * S) with hB
  have hSRS (x : E) : S (R (S x)) = B x := by
    have e : S * R * S = B := by rw [hB, ← h.eq, mul_assoc]
    exact congrArg (fun L : E →L[ℝ] E => L x) e
  have hBsa : adjoint B = B := by
    rw [← star_eq_adjoint, hB, star_mul, star_mul, hS.star_eq, hR.star_eq]
    exact ((h.mul_right h).eq).symm
  have hSa (ξ : E) : S (a ξ) = m • S (R c) + (√q • B) ξ := by
    simp only [a, map_add, map_smul, hSRS, _root_.smul_apply]
  have hT : adjoint (√q • B) = √q • B := by
    rw [← star_eq_adjoint, star_smul, star_trivial, star_eq_adjoint, hBsa]
  refine ⟨?_, ?_, ?_⟩
  · simp only [← real_inner_self_eq_norm_sq, hSa]
    rw [integral_inner_add_apply_add_apply_stdGaussian, hT, inner_smul_left, inner_smul_right]
    have e : (√q • B) ∘L (√q • B) = q • (B * B) := by
      rw [smul_comp, comp_smul, smul_smul, Real.mul_self_sqrt hq]
      rfl
    rw [e, toLinearMap_smul, map_smul, smul_eq_mul, conj_trivial]
    ring
  · have e (ξ : E) : inner ℝ (a ξ) c =
        inner ℝ (m • R c + (√q • (R * S)) ξ) (c + (0 : E →L[ℝ] E) ξ) := by
      simp only [a, map_add, map_smul, _root_.smul_apply, mul_apply_eq_comp, _root_.zero_apply,
        add_zero]
    simp only [e]
    rw [integral_inner_add_apply_add_apply_stdGaussian, comp_zero, toLinearMap_zero, map_zero,
      add_zero, inner_smul_left, conj_trivial]
  · have e (ξ : E) : inner ℝ (S (a ξ)) ξ =
        inner ℝ (m • S (R c) + (√q • B) ξ) (0 + ContinuousLinearMap.id ℝ E ξ) := by
      rw [hSa, zero_add, id_apply]
    simp only [e]
    rw [integral_inner_add_apply_add_apply_stdGaussian, hT, comp_id, inner_zero_right, zero_add,
      toLinearMap_smul, map_smul, smul_eq_mul]

end LeanMachineLearning
