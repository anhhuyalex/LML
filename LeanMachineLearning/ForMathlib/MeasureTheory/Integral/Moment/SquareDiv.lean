/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Jensen's inequality for the square divided by a weight

The function `(u, z) ↦ ‖u‖ ^ 2 / z` is convex for `z > 0`. So the square of a mean divided by the
mean of a weight is at most the mean of the quotient. In inference `z` is a likelihood and `u` its
product with an observable, and `‖∫ u‖ ^ 2 / ∫ z` is the contribution of an observation to the
second moment of a posterior mean. The second result then says that this second moment decreases if
a part of the observation is averaged out.

## Main results

* `MeasureTheory.integrable_of_norm_sq_div`: `u` is integrable if `z` and `‖u‖ ^ 2 / z` are.
* `MeasureTheory.norm_sq_integral_div_integral_le`: Jensen's inequality.
* `MeasureTheory.integrable_norm_sq_integral_div_integral`,
  `MeasureTheory.integral_norm_sq_integral_div_integral_le`: the inequality for a part of the
  variables of a product measure.
-/

public section

open Filter

namespace MeasureTheory

variable {Ω H E : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [NormedAddCommGroup E]
  {μ : Measure Ω} {u : Ω → E} {z : Ω → ℝ}

/-- If a positive weight `z` and the quotient `‖u‖ ^ 2 / z` are integrable, then `u` is
integrable. -/
theorem integrable_of_norm_sq_div (hz : ∀ᵐ ω ∂μ, 0 < z ω) (hzi : Integrable z μ)
    (hu : AEStronglyMeasurable u μ) (hi : Integrable (fun ω => ‖u ω‖ ^ 2 / z ω) μ) :
    Integrable u μ := by
  refine (hi.add hzi).mono' hu (hz.mono fun ω h => ?_)
  rw [Pi.add_apply, div_add' _ _ _ h.ne', le_div_iff₀ h]
  nlinarith [sq_nonneg (‖u ω‖ - z ω), sq_nonneg ‖u ω‖, norm_nonneg (u ω)]

variable [NormedSpace ℝ E]

/-- **Jensen's inequality for `‖u‖ ^ 2 / z`**, for a positive weight `z`. The measure does not have
to be finite. -/
theorem norm_sq_integral_div_integral_le (hz : ∀ᵐ ω ∂μ, 0 < z ω) (hzi : Integrable z μ)
    (hu : AEStronglyMeasurable u μ) (hi : Integrable (fun ω => ‖u ω‖ ^ 2 / z ω) μ) :
    ‖∫ ω, u ω ∂μ‖ ^ 2 / ∫ ω, z ω ∂μ ≤ ∫ ω, ‖u ω‖ ^ 2 / z ω ∂μ := by
  have hn := (integrable_of_norm_sq_div hz hzi hu hi).norm
  have hz0 : 0 ≤ ∫ ω, z ω ∂μ := integral_nonneg_of_ae (hz.mono fun _ h => h.le)
  rcases hz0.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact integral_nonneg_of_ae (hz.mono fun ω h => by positivity)
  set l := (∫ ω, ‖u ω‖ ∂μ) / ∫ ω, z ω ∂μ with hl
  calc ‖∫ ω, u ω ∂μ‖ ^ 2 / ∫ ω, z ω ∂μ
      ≤ (∫ ω, ‖u ω‖ ∂μ) ^ 2 / ∫ ω, z ω ∂μ := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ = ∫ ω, (2 * l * ‖u ω‖ - l ^ 2 * z ω) ∂μ := by
        rw [integral_sub (hn.const_mul _) (hzi.const_mul _), integral_const_mul,
          integral_const_mul, hl]
        field_simp
        ring
    _ ≤ ∫ ω, ‖u ω‖ ^ 2 / z ω ∂μ := by
        refine integral_mono_ae ((hn.const_mul _).sub (hzi.const_mul _)) hi (hz.mono fun ω h => ?_)
        rw [le_div_iff₀ h]
        nlinarith [sq_nonneg (‖u ω‖ - l * z ω)]

/-- If `z > 0` and `‖u‖ ^ 2 / z` are integrable on a product, then `‖∫ u‖ ^ 2 / ∫ z`, with the
integrals over the second variable, is integrable. -/
theorem integrable_norm_sq_integral_div_integral {ν : Measure H} [SFinite μ] [SFinite ν]
    {u : Ω × H → E} {z : Ω × H → ℝ} (hz : ∀ᵐ p ∂μ.prod ν, 0 < z p) (hzi : Integrable z (μ.prod ν))
    (hu : AEStronglyMeasurable u (μ.prod ν))
    (hi : Integrable (fun p => ‖u p‖ ^ 2 / z p) (μ.prod ν)) :
    Integrable (fun ω => ‖∫ η, u (ω, η) ∂ν‖ ^ 2 / ∫ η, z (ω, η) ∂ν) μ := by
  refine hi.integral_prod_left.mono' ((hu.integral_prod_right'.norm.aemeasurable.pow_const 2).div
    hzi.aestronglyMeasurable.integral_prod_right'.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hz, hzi.prod_right_ae, hi.prod_right_ae,
    hu.prodMk_left] with ω h1 h2 h3 h4
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
    (integral_nonneg_of_ae (h1.mono fun _ h => h.le)))]
  exact norm_sq_integral_div_integral_le h1 h2 h4 h3

/-- **Averaging out a part of the variables decreases the mean of `‖u‖ ^ 2 / z`.** -/
theorem integral_norm_sq_integral_div_integral_le {ν : Measure H} [SFinite μ] [SFinite ν]
    {u : Ω × H → E} {z : Ω × H → ℝ} (hz : ∀ᵐ p ∂μ.prod ν, 0 < z p) (hzi : Integrable z (μ.prod ν))
    (hu : AEStronglyMeasurable u (μ.prod ν))
    (hi : Integrable (fun p => ‖u p‖ ^ 2 / z p) (μ.prod ν)) :
    ∫ ω, ‖∫ η, u (ω, η) ∂ν‖ ^ 2 / ∫ η, z (ω, η) ∂ν ∂μ ≤ ∫ p, ‖u p‖ ^ 2 / z p ∂μ.prod ν := by
  rw [integral_prod _ hi]
  refine integral_mono_ae (integrable_norm_sq_integral_div_integral hz hzi hu hi)
    hi.integral_prod_left ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hz, hzi.prod_right_ae, hi.prod_right_ae,
    hu.prodMk_left] with ω h1 h2 h3 h4
  exact norm_sq_integral_div_integral_le h1 h2 h4 h3

end MeasureTheory
