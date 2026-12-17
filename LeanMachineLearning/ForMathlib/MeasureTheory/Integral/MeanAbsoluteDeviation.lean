/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean absolute deviations

The mean absolute deviation of a function of two independent variables is at most the mean of its
deviation for a fixed first variable plus the deviation of the conditional mean. If a function has
mean zero, its integral over a set is at most half of its mean absolute value.
-/

@[expose] public section

namespace MeasureTheory

/-- **The mean absolute deviation on a product space** is at most the mean of the deviations of the
sections plus the deviation of the means of the sections. -/
theorem integral_norm_sub_integral_prod_le {S Ω E : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure S} {ν : Measure Ω} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {f : S × Ω → E} (hf : Integrable f (μ.prod ν)) (c : E) :
    ∫ x, ‖f x - c‖ ∂(μ.prod ν) ≤
      ∫ s, ∫ ω, ‖f (s, ω) - ∫ ω', f (s, ω') ∂ν‖ ∂ν ∂μ + ∫ s, ‖∫ ω, f (s, ω) ∂ν - c‖ ∂μ := by
  have h1 : Integrable (fun x : S × Ω => f x - ∫ ω', f (x.1, ω') ∂ν) (μ.prod ν) :=
    hf.sub (hf.integral_prod_left.comp_fst ν)
  have h2 : Integrable (fun s => ∫ ω, f (s, ω) ∂ν - c) μ :=
    hf.integral_prod_left.sub (integrable_const c)
  rw [← integral_prod (fun x : S × Ω => ‖f x - ∫ ω', f (x.1, ω') ∂ν‖) h1.norm,
    show ∫ s, ‖∫ ω, f (s, ω) ∂ν - c‖ ∂μ = ∫ x : S × Ω, ‖∫ ω, f (x.1, ω) ∂ν - c‖ ∂(μ.prod ν) by
      simpa using (integral_fun_fst (μ := μ) (ν := ν) fun s => ‖∫ ω, f (s, ω) ∂ν - c‖).symm,
    ← integral_add h1.norm (h2.norm.comp_fst ν)]
  exact integral_mono (hf.sub (integrable_const c)).norm (h1.norm.add (h2.norm.comp_fst ν))
    fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- If a function has the integral zero, then its integral over a set is at most half of its norm in
`L¹`: the integrals over the set and over the complement have the same norm. -/
theorem two_mul_norm_setIntegral_le {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : α → E} (hr : Integrable r μ)
    (h0 : ∫ x, r x ∂μ = 0) {A : Set α} (hA : MeasurableSet A) :
    2 * ‖∫ x in A, r x ∂μ‖ ≤ ∫ x, ‖r x‖ ∂μ := by
  have h1 : ‖∫ x in A, r x ∂μ‖ = ‖∫ x in Aᶜ, r x ∂μ‖ := by
    rw [← norm_neg, ← zero_sub, ← h0, ← integral_add_compl hA hr, add_sub_cancel_left]
  rw [two_mul, ← integral_add_compl hA hr.norm]
  nth_rewrite 2 [h1]
  exact add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)

/-- **The mean absolute deviation on a product space** is at most the sum of the means of the
deviations in each of the two variables, for the other variable fixed. -/
theorem integral_abs_sub_integral_prod_le_add {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {μ : Measure S} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : S × Ω → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ x, |f x - ∫ y, f y ∂(μ.prod ν)| ∂(μ.prod ν) ≤
      ∫ s, ∫ ω, |f (s, ω) - ∫ ω', f (s, ω') ∂ν| ∂ν ∂μ +
        ∫ ω, ∫ s, |f (s, ω) - ∫ s', f (s', ω) ∂μ| ∂μ ∂ν := by
  refine (integral_norm_sub_integral_prod_le hf _).trans (add_le_add le_rfl ?_)
  have h1 : Integrable (fun x : S × Ω => f x - ∫ s', f (s', x.2) ∂μ) (μ.prod ν) :=
    hf.sub (hf.integral_prod_right.comp_snd μ)
  rw [← integral_integral_swap (f := fun s ω => |f (s, ω) - ∫ s', f (s', ω) ∂μ|) h1.abs]
  refine integral_mono_ae (hf.integral_prod_left.sub (integrable_const _)).abs
    h1.abs.integral_prod_left ?_
  filter_upwards [hf.prod_right_ae] with s hs
  rw [integral_prod_symm f hf, ← integral_sub hs hf.integral_prod_right]
  exact abs_integral_le_integral_abs

end MeasureTheory
