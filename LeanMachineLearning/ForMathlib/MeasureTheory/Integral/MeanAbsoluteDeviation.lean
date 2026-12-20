/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean absolute deviations

The mean absolute deviation of a function of two independent variables is at most the mean of its
deviation for a fixed first variable plus the deviation of the conditional mean. If a function has
mean zero, its integral over a set is at most half of its mean absolute value. A perturbation by
at most `c` changes the mean absolute deviation by at most `2 c`. The mean absolute deviation is
continuous under bounded almost-everywhere convergence.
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

/-- **The mean absolute deviation under a bounded perturbation:** if `|X - Y| ≤ c` almost surely,
then `𝔼 |X - 𝔼 X| ≤ 𝔼 |Y - 𝔼 Y| + 2 c`. -/
theorem integral_abs_sub_integral_le_of_ae_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Integrable X μ)
    (hY : Integrable Y μ) {c : ℝ} (hXY : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ c) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ ≤ ∫ ω, |Y ω - ∫ ω', Y ω' ∂μ| ∂μ + 2 * c := by
  have hmean : |∫ ω, X ω ∂μ - ∫ ω, Y ω ∂μ| ≤ c := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => X ω - Y ω)
      (hXY.mono fun ω h => (Real.norm_eq_abs _).trans_le h)
    rwa [probReal_univ, mul_one, integral_sub hX hY, Real.norm_eq_abs] at h
  have hdev : Integrable (fun ω => |Y ω - ∫ ω', Y ω' ∂μ|) μ :=
    (hY.sub (integrable_const _)).abs
  calc ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ
      ≤ ∫ ω, (|Y ω - ∫ ω', Y ω' ∂μ| + 2 * c) ∂μ := by
        refine integral_mono_ae (hX.sub (integrable_const _)).abs
          (hdev.add (integrable_const _)) (hXY.mono fun ω h => ?_)
        have h3 := abs_add_three (Y ω - ∫ ω', Y ω' ∂μ) (X ω - Y ω)
          (∫ ω', Y ω' ∂μ - ∫ ω', X ω' ∂μ)
        rw [abs_sub_comm (∫ ω', Y ω' ∂μ)] at h3
        have h4 : Y ω - ∫ ω', Y ω' ∂μ + (X ω - Y ω) + (∫ ω', Y ω' ∂μ - ∫ ω', X ω' ∂μ) =
            X ω - ∫ ω', X ω' ∂μ := by ring
        rw [h4] at h3
        linarith
    _ = ∫ ω, |Y ω - ∫ ω', Y ω' ∂μ| ∂μ + 2 * c := by
        rw [integral_add hdev (integrable_const _), integral_const, probReal_univ, one_smul]

open Filter Topology in
/-- **Bounded convergence of the mean absolute deviation**: if `X i → Y` almost everywhere along a
countably generated filter and eventually `‖X i‖ ≤ B` almost everywhere, then
`∫ ‖X i - ∫ X i‖ → ∫ ‖Y - ∫ Y‖` for a finite measure. -/
theorem tendsto_integral_norm_sub_integral_of_ae_tendsto {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {X : ι → Ω → E} {Y : Ω → E} {B : ℝ}
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (X i) μ) (hB : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) l (𝓝 (Y ω))) :
    Tendsto (fun i => ∫ ω, ‖X i ω - ∫ ω', X i ω' ∂μ‖ ∂μ) l (𝓝 (∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ∂μ)) := by
  have hmean : Tendsto (fun i => ∫ ω, X i ω ∂μ) l (𝓝 (∫ ω, Y ω ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B) hm hB (integrable_const B) hlim
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B + B * μ.real Set.univ)
    (hm.mono fun i hi => (hi.sub aestronglyMeasurable_const).norm) ?_ (integrable_const _)
    (hlim.mono fun ω hω => (hω.sub hmean).norm)
  filter_upwards [hB] with i hi
  have hmi := norm_integral_le_of_norm_le_const (μ := μ) (C := B) hi
  filter_upwards [hi] with ω hω
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add hω hmi)

end MeasureTheory
