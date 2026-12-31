/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Potential
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WassersteinOneDuality
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm

/-!
# Stein's method for the standard Gaussian law in any dimension

Let `γ` be the standard Gaussian law of `ℝⁿ` and `L g = Δ g - ⟪x, ∇ g⟫` the Ornstein–Uhlenbeck
generator. The Poisson equation `L (𝒢 f) = ∫ f dγ - f` of the potential turns the difference of the
expectations of a Lipschitz function `f` under a probability measure `μ` and under `γ` into
`-∫ L (𝒢 f) dμ`. Since `𝒢 f` has gradient at most `1` and Hessian at most `√(2/π)` when `f` is
`1`-Lipschitz, the Wasserstein distance `W₁(μ, γ)` is at most the supremum of `|∫ L g dμ|` over the
functions `g` of class `C²` with these two bounds. The constants do not depend on the dimension.

## Main results

* `ProbabilityTheory.integral_sub_integral_stdGaussian_eq`: `∫ f dμ - ∫ f dγ = -∫ L (𝒢 f) dμ`.
* `ProbabilityTheory.wassersteinEDist_stdGaussian_le_iSup`: the bound on `W₁(μ, γ)`.
* `ProbabilityTheory.eq_stdGaussian_iff_forall_integral_ouGenerator_eq_zero`: `μ = γ` if and only if
  `∫ L g dμ = 0` for every `g` of the class.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 9.12 and Example 9.13.
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]

/-- **Stein's identity for a difference of expectations.** For a Lipschitz function `f`, integrable
for the probability measure `μ`, `∫ f dμ - ∫ f dγ = -∫ L (𝒢 f) dμ`. -/
theorem integral_sub_integral_stdGaussian_eq {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hμ : Integrable f μ) :
    ∫ x, f x ∂μ - ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι) =
      -∫ x, ouGenerator (ouPotential f) x ∂μ := by
  simp [ouGenerator_ouPotential hf, integral_sub (integrable_const _) hμ]

/-- **Stein's method in dimension `n`.** For every probability measure `μ` on `ℝⁿ`,
`W₁(μ, γ)` is at most the supremum of `|∫ L g dμ|`, `L g = Δ g - ⟪x, ∇ g⟫`, over the functions `g`
of class `C²` with `‖∇ g‖ ≤ 1` and `‖∇² g‖ ≤ √(2/π)`. No moment of `μ` is assumed: without a finite
first moment both sides are infinite. -/
theorem wassersteinEDist_stdGaussian_le_iSup (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    wassersteinEDist 1 μ (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ⨆ (g : EuclideanSpace ℝ ι → ℝ) (_ : ContDiff ℝ 2 g) (_ : ∀ x, ‖fderiv ℝ g x‖ ≤ 1)
        (_ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ √(2 / π)), ‖∫ x, ouGenerator g x ∂μ‖ₑ := by
  refine wassersteinEDist_one_le_of_forall_integrable_lipschitzWith
    (hasFiniteMoment_iff_memLp_id.2 (IsGaussian.hasGaussianLaw_id.memLp ENNReal.one_ne_top))
    fun f hf hfμ ↦ ?_
  rw [integral_sub_integral_stdGaussian_eq hf hfμ]
  refine (ofReal_le_eNorm _).trans ?_
  rw [eNorm_neg]
  exact le_iSup₂_of_le (ouPotential f) (contDiff_ouPotential hf)
    (le_iSup₂_of_le (by simpa using norm_fderiv_ouPotential_le hf)
      (by simpa using norm_fderiv_fderiv_ouPotential_le hf) le_rfl)

/-- **Integration by parts characterizes the standard Gaussian law.** A probability measure `μ` on
`ℝⁿ` is the standard Gaussian law if and only if `∫ (Δ g - ⟪x, ∇ g⟫) dμ = 0` for every `g` of class
`C²` with `‖∇ g‖ ≤ 1` and `‖∇² g‖ ≤ √(2/π)`. -/
theorem eq_stdGaussian_iff_forall_integral_ouGenerator_eq_zero :
    μ = stdGaussian (EuclideanSpace ℝ ι) ↔
      ∀ g : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 g → (∀ x, ‖fderiv ℝ g x‖ ≤ 1) →
        (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ √(2 / π)) → ∫ x, ouGenerator g x ∂μ = 0 := by
  refine ⟨?_, fun h ↦ eq_of_wassersteinEDist_eq_zero one_ne_zero _ _
    (le_antisymm ((wassersteinEDist_stdGaussian_le_iSup μ).trans ?_) zero_le)⟩
  · rintro rfl g hg - hg2
    refine integral_ouGenerator_eq_zero (C := √(2 / π)) (m := 0)
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) fun x ↦ ?_
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    simpa using hg2 x
  · simp only [iSup_le_iff]
    intro g hg hg1 hg2
    rw [h g hg hg1 hg2, eNorm_zero]

end ProbabilityTheory
