/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GeneralCovariance
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# A logarithmic Sobolev inequality for Gamma laws

Let `ξ` have the Gamma law with the shape `k / 2` and the rate `r`, for a positive integer `k`. Then
`Ent f(ξ)² ≤ (4 / r) 𝔼 [ξ f'(ξ)²]`.
The weight `ξ` comes from a representation of `ξ`: if `Z` is a standard Gaussian vector in dimension
`k`, then `‖Z‖² / (2 r)` has the law of `ξ`, and the squared gradient of `z ↦ f (‖z‖² / (2 r))` is
`(2 / r) (‖z‖² / (2 r)) f' (‖z‖² / (2 r))²`. So the inequality follows from the Gaussian logarithmic
Sobolev inequality. The exponential law is the case `k = 2`.

The Poincaré inequality with the same weight, for all shapes, is
`ProbabilityTheory.evariance_le_lintegral_id_mul_deriv_sq_gammaMeasure`.

## Main results

* `ProbabilityTheory.measurePreserving_norm_sq_div_gammaMeasure`: the Gaussian representation.
* `ProbabilityTheory.integrable_sq_mul_log_sq_and_entropy_sq_gammaMeasure_le`: the inequality for
  Gamma laws whose shape is a multiple of `1 / 2`.
* `ProbabilityTheory.integrable_sq_mul_log_sq_and_entropy_sq_expMeasure_le`: the inequality for the
  exponential law.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.11.
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability
open scoped InnerProductSpace

namespace ProbabilityTheory

/-- If `Z` is a standard Gaussian vector in dimension `k`, then `‖Z‖² / (2 r)` has the Gamma law
with the shape `k / 2` and the rate `r`. -/
theorem measurePreserving_norm_sq_div_gammaMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun z : E ↦ (2 * r)⁻¹ * ‖z‖ ^ 2) (stdGaussian E)
      (gammaMeasure (Module.finrank ℝ E / 2) r) := by
  have h0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  refine ⟨by fun_prop, ?_⟩
  have h := congrArg (Measure.map ((2 * r)⁻¹ * ·)) (stdGaussian_map_norm_sq E)
  rw [Measure.map_map (by fun_prop) (by fun_prop), chiSquaredMeasure_eq_gammaMeasure h0,
    gammaMeasure_map_const_mul (by positivity)] at h
  refine h.trans (congrArg (gammaMeasure _) ?_)
  field_simp

variable {f : ℝ → ℝ} {r : ℝ}

/-- **The logarithmic Sobolev inequality for Gamma laws** with the shape `k / 2`, for a positive
integer `k`: `Ent f(ξ)² ≤ (4 / r) 𝔼 [ξ f'(ξ)²]`. -/
theorem integrable_sq_mul_log_sq_and_entropy_sq_gammaMeasure_le (hf : ContDiff ℝ 1 f) {k : ℕ}
    (hk : k ≠ 0) (hr : 0 < r)
    (hi : Integrable (fun x ↦ x * deriv f x ^ 2) (gammaMeasure (k / 2) r)) :
    Integrable (fun x ↦ f x ^ 2 * log (f x ^ 2)) (gammaMeasure (k / 2) r) ∧
      (gammaMeasure (k / 2) r).entropy (fun x ↦ f x ^ 2) ≤
        4 / r * ∫ x, x * deriv f x ^ 2 ∂gammaMeasure (k / 2) r := by
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hk)
  let E := EuclideanSpace ℝ (Fin k)
  have hA := measurePreserving_norm_sq_div_gammaMeasure E hr
  rw [finrank_euclideanSpace_fin] at hA
  have hg : ContDiff ℝ 1 fun z : E ↦ f ((2 * r)⁻¹ * ‖z‖ ^ 2) :=
    hf.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hD (z : E) : Var[fderiv ℝ (fun z : E ↦ f ((2 * r)⁻¹ * ‖z‖ ^ 2)) z; stdGaussian E] =
      2 / r * ((2 * r)⁻¹ * ‖z‖ ^ 2 * deriv f ((2 * r)⁻¹ * ‖z‖ ^ 2) ^ 2) := by
    have h1 := ((hf.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt z
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (2 * r)⁻¹)).fderiv
    simp only [Function.comp_def] at h1
    rw [variance_dual_stdGaussian, h1, ← ofNat_smul_eq_nsmul ℝ 2]
    simp only [norm_smul, innerSL_apply_norm, mul_pow, norm_eq_abs, sq_abs]
    field_simp
  have hi' : Integrable (fun z : E ↦ 2 / r * ((2 * r)⁻¹ * ‖z‖ ^ 2 *
      deriv f ((2 * r)⁻¹ * ‖z‖ ^ 2) ^ 2)) (stdGaussian E) :=
    (hA.integrable_comp_of_integrable hi).const_mul _
  have key := IsGaussian.integrable_sq_mul_log_sq_and_entropy_sq_le (stdGaussian E) hg
    (by simpa only [hD] using hi')
  simp only [hD] at key
  have hc := hf.continuous
  refine ⟨?_, ?_⟩
  · have hm : AEStronglyMeasurable (fun x ↦ f x ^ 2 * log (f x ^ 2)) (gammaMeasure (k / 2) r) :=
      (by fun_prop : Measurable _).aestronglyMeasurable
    rw [← hA.map_eq] at hm ⊢
    exact (integrable_map_measure hm hA.aemeasurable).2 key.1
  · rw [← hA.entropy_comp (g := fun x ↦ f x ^ 2) (by fun_prop)]
    refine key.2.trans_eq ?_
    rw [integral_const_mul, ← (HasLaw.mk hA.aemeasurable hA.map_eq).integral_comp hi.1]
    simp only [Function.comp_def]
    ring

/-- **The logarithmic Sobolev inequality for the exponential law** (Boucheron, Lugosi and Massart,
Exercise 6.11, for the rate `1`): `Ent f(ξ)² ≤ (4 / r) 𝔼 [ξ f'(ξ)²]`. -/
theorem integrable_sq_mul_log_sq_and_entropy_sq_expMeasure_le (hf : ContDiff ℝ 1 f) (hr : 0 < r)
    (hi : Integrable (fun x ↦ x * deriv f x ^ 2) (expMeasure r)) :
    Integrable (fun x ↦ f x ^ 2 * log (f x ^ 2)) (expMeasure r) ∧
      (expMeasure r).entropy (fun x ↦ f x ^ 2) ≤
        4 / r * ∫ x, x * deriv f x ^ 2 ∂expMeasure r := by
  have h : expMeasure r = gammaMeasure ((2 : ℕ) / 2) r := by simp [expMeasure]
  rw [h] at hi ⊢
  exact integrable_sq_mul_log_sq_and_entropy_sq_gammaMeasure_le hf two_ne_zero hr hi

end ProbabilityTheory
