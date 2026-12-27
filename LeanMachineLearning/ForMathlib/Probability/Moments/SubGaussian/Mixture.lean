/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Azuma

/-!
# Sub-Gaussian variables under a mixture of laws

Let `Y` have the law `ν`, and let `Z` have the law `η y` given `Y = y`. If a function `g Y` is
sub-Gaussian, and `F Z - g y` is sub-Gaussian for almost every `y`, then `F Z` is sub-Gaussian, and
the variance proxies add up. For `g y = E[F Z | Y = y] - E[F Z]` this is one step of the martingale
method. In that method the bounds under `η y` come from Hoeffding's lemma, which is stated here for
the oscillation of the variable.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.comp_of_ae`: sub-Gaussian variables under a mixture.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_abs_sub_le`: Hoeffding's lemma for the
  oscillation.

## References

* R. van Handel, *Probability in High Dimension*, Lemmas 3.6 and 3.7.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **A mixture of sub-Gaussian laws is sub-Gaussian.** If `g` is sub-Gaussian under `ν` with the
variance proxy `c₁`, and `F - g y` is sub-Gaussian under almost every `η y` with the variance proxy
`c₂`, then `F` is sub-Gaussian under the mixture `∫ η y dν` with the variance proxy `c₁ + c₂`. -/
theorem HasSubgaussianMGF.comp_of_ae {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Y} {η : Kernel Y Z} {F : Z → ℝ} {g : Y → ℝ}
    {c₁ c₂ : ℝ≥0} (hF : AEStronglyMeasurable F (η ∘ₘ ν)) (hg : HasSubgaussianMGF g c₁ ν)
    (h : ∀ᵐ y ∂ν, HasSubgaussianMGF (fun z ↦ F z - g y) c₂ (η y)) :
    HasSubgaussianMGF F (c₁ + c₂) (η ∘ₘ ν) := by
  have hexp (t : ℝ) (y : Y) (z : Z) :
      Real.exp (t * F z) = Real.exp (t * g y) * Real.exp (t * (F z - g y)) := by
    rw [← Real.exp_add]
    ring_nf
  have hle (t : ℝ) : ∀ᵐ y ∂ν, ∫ z, Real.exp (t * F z) ∂η y ≤
      Real.exp (t * g y) * Real.exp (c₂ * t ^ 2 / 2) := by
    filter_upwards [h] with y hy
    simp only [hexp t y, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hy.mgf_le t) (Real.exp_pos _).le
  have hm (t : ℝ) : AEStronglyMeasurable (fun z ↦ Real.exp (t * F z)) (η ∘ₘ ν) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hF.const_mul t)
  have hbound (t : ℝ) := (hg.integrable_exp_mul t).mul_const (Real.exp (c₂ * t ^ 2 / 2))
  have hint (t : ℝ) : Integrable (fun y ↦ ∫ z, Real.exp (t * F z) ∂η y) ν := by
    refine (hbound t).mono' (Measure.aestronglyMeasurable_integral_bind η.aemeasurable (hm t)) ?_
    filter_upwards [hle t] with y hy
    rwa [Real.norm_of_nonneg (integral_nonneg fun z ↦ (Real.exp_pos _).le)]
  have hi (t : ℝ) : Integrable (fun z ↦ Real.exp (t * F z)) (η ∘ₘ ν) := by
    refine (Measure.integrable_comp_iff (hm t)).2 ⟨?_, ?_⟩
    · filter_upwards [h] with y hy
      simpa only [hexp t y] using (hy.integrable_exp_mul t).const_mul _
    · simpa only [Real.norm_eq_abs, Real.abs_exp] using hint t
  refine ⟨hi, fun t ↦ ?_⟩
  rw [mgf, Measure.integral_bind η.aemeasurable (hi t)]
  calc ∫ y, ∫ z, Real.exp (t * F z) ∂η y ∂ν
      ≤ ∫ y, Real.exp (t * g y) * Real.exp (c₂ * t ^ 2 / 2) ∂ν :=
        integral_mono_ae (hint t) (hbound t) (hle t)
    _ ≤ Real.exp (c₁ * t ^ 2 / 2) * Real.exp (c₂ * t ^ 2 / 2) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hg.mgf_le t) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add, NNReal.coe_add]
        ring_nf

/-- **Hoeffding's lemma for the oscillation.** A random variable with the oscillation `C` is
sub-Gaussian about its mean, with the variance proxy `(C / 2) ^ 2`. -/
theorem hasSubgaussianMGF_sub_integral_of_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) {C : ℝ≥0}
    (h : ∀ a b, |Y a - Y b| ≤ C) :
    HasSubgaussianMGF (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) ((C / 2) ^ 2) μ := by
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine integrable_exp_mul_of_mem_Icc (a := Y a - C - ∫ ω', Y ω' ∂μ)
      (b := Y a + C - ∫ ω', Y ω' ∂μ) (hY.sub_const _) (ae_of_all _ fun b ↦ ?_)
    have := abs_le.1 (h a b)
    constructor <;> linarith
  · simpa [mgf] using μ.integral_exp_mul_sub_integral_le_of_abs_sub_le hY h t

end ProbabilityTheory
