/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# The constant in Hoeffding's lemma is optimal

By Hoeffding's lemma a random variable with values in `[a, b]` is sub-Gaussian about its mean with
the variance proxy `((b - a) / 2)²`. The variable that takes the values `a` and `b` with probability
`1 / 2` has this number as its variance, and the variance is at most the variance proxy.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_two_point_iff`: the variance proxies of this variable.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.2.
-/

open MeasureTheory
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

/-- **Hoeffding's lemma is sharp**: under the law with the masses `1 / 2` at `a` and `b`, the
identity is sub-Gaussian about its mean with the variance proxy `c` if and only if
`((b - a) / 2)² ≤ c`. -/
theorem hasSubgaussianMGF_two_point_iff {a b : ℝ} {c : ℝ≥0} :
    HasSubgaussianMGF (fun x ↦ x - (a + b) / 2) c
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)) ↔ ((b - a) / 2) ^ 2 ≤ c := by
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b) with hμ
  have : IsProbabilityMeasure μ := ⟨by simp [hμ, ENNReal.inv_two_add_inv_two]⟩
  have hint (f : ℝ → ℝ) : ∫ x, f x ∂μ = (f a + f b) / 2 := by
    rw [hμ, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    rw [integral_dirac, integral_dirac]
    simp [div_eq_inv_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.integral_sq_le
    rw [hint] at this
    linarith
  · have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (min a b) (max a b) := by
      simp [hμ]
    have hH := hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ ↦ x) aemeasurable_id hae
    rw [hint] at hH
    have hc : (‖max a b - min a b‖₊ / 2) ^ 2 ≤ c := by
      rw [← NNReal.coe_le_coe]
      refine le_trans (le_of_eq ?_) h
      simp [max_sub_min_eq_abs, div_pow]
    refine ⟨hH.integrable_exp_mul, fun t ↦ (hH.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
    gcongr

end ProbabilityTheory
