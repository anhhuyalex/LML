/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# The density of a Gaussian scale mixture

A standard Gaussian vector multiplied by the square root of an independent positive random variance
has a Lebesgue density, obtained by mixing the Gaussian product densities.

## Main results

* `ProbabilityTheory.map_sqrt_mul_pi_gaussianReal_eq_withDensity`.

## References

* No source found for this form; it is Tonelli's theorem.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The product of the centred Gaussian densities of variance `v` at the coordinates of `y`. -/
lemma prod_gaussianPDF_eq_ofReal {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v) (y : ι → ℝ) :
    ∏ i, gaussianPDF 0 v.toNNReal (y i) = ENNReal.ofReal
      ((√(2 * Real.pi * v))⁻¹ ^ Fintype.card ι * Real.exp (-(∑ i, y i ^ 2) / (2 * v))) := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hv.le, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Integrating a rescaled standard Gaussian vector against its Lebesgue density. -/
lemma lintegral_comp_sqrt_mul_pi_gaussianReal {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (fun i => √v * g i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫⁻ y, (∏ i, gaussianPDF 0 v.toNNReal (y i)) * F y := by
  have h0 : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hlaw : (Measure.pi fun _ : ι => gaussianReal 0 v.toNNReal) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map fun g i => √v * g i := by
    have h := TauCeti.Probability.pi_gaussianReal_zero_eq_map_smul (ι := ι) v.toNNReal
    rw [Real.coe_toNNReal _ hv.le] at h
    exact h
  have hdens : (Measure.pi fun _ : ι => gaussianReal 0 v.toNNReal) =
      (volume : Measure (ι → ℝ)).withDensity fun y => ∏ i, gaussianPDF 0 v.toNNReal (y i) :=
    TauCeti.Probability.pi_gaussianReal_eq_withDensity_prod_gaussianPDF
      (μ := fun _ : ι => (0 : ℝ)) fun _ => h0
  have hm : Measurable fun y : ι → ℝ => ∏ i, gaussianPDF 0 v.toNNReal (y i) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
  rw [← lintegral_map (μ := Measure.pi fun _ : ι => gaussianReal 0 1) hF
    (show Measurable fun g : ι → ℝ => fun i => √v * g i by fun_prop), ← hlaw, hdens]
  exact lintegral_withDensity_eq_lintegral_mul volume hm hF

/-- **Density of a Gaussian scale mixture.** If `V` is `μ`-a.e. positive, then `√V · g`, with `g` an
independent standard Gaussian vector, has Lebesgue density `y ↦ ∫ ∏ i, φ_{V a} (y i) dμ a`. -/
theorem map_sqrt_mul_pi_gaussianReal_eq_withDensity {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [SFinite μ] {V : α → ℝ} (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a) :
    (μ.prod (Measure.pi fun _ : ι => gaussianReal 0 1)).map (fun p i => √(V p.1) * p.2 i) =
      volume.withDensity fun y : ι → ℝ =>
        ∫⁻ a, ∏ i, gaussianPDF 0 (V a).toNNReal (y i) ∂μ := by
  obtain ⟨G, hG⟩ : ∃ G : α → (ι → ℝ) → ℝ≥0∞,
      G = fun a y => ∏ i, gaussianPDF 0 (V a).toNNReal (y i) := ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    rw [hG]
    refine Finset.measurable_fun_prod _ fun i _ => Measurable.ennreal_ofReal ?_
    have hv : Measurable fun q : α × (ι → ℝ) => ((V q.1).toNNReal : ℝ) :=
      (hV.comp measurable_fst).real_toNNReal.coe_nnreal_real
    have hy : Measurable fun q : α × (ι → ℝ) => q.2 i := (measurable_pi_apply i).comp measurable_snd
    change Measurable fun q : α × (ι → ℝ) => (√(2 * Real.pi * ((V q.1).toNNReal : ℝ)))⁻¹ *
      Real.exp (-(q.2 i - 0) ^ 2 / (2 * ((V q.1).toNNReal : ℝ)))
    exact ((hv.const_mul _).sqrt.inv).mul
      (Real.measurable_exp.comp (((hy.sub_const 0).pow_const 2).neg.div (hv.const_mul 2)))
  have hinner : ∀ (F : (ι → ℝ) → ℝ≥0∞), Measurable F → ∀ᵐ a ∂μ,
      ∫⁻ g, F (fun i => √(V a) * g i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
        ∫⁻ y, G a y * F y := fun F hF => by
    rw [hG]
    exact hpos.mono fun a ha => lintegral_comp_sqrt_mul_pi_gaussianReal ha hF
  have hR : (fun y : ι → ℝ => ∫⁻ a, ∏ i, gaussianPDF 0 (V a).toNNReal (y i) ∂μ) =
      fun y => ∫⁻ a, G a y ∂μ := by rw [hG]
  rw [hR]
  clear hR hG
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hm : Measurable fun p : α × (ι → ℝ) => fun i => √(V p.1) * p.2 i := by fun_prop
  have hFm : Measurable fun p : α × (ι → ℝ) => F (fun i => √(V p.1) * p.2 i) := hF.comp hm
  have hGF : Measurable (Function.uncurry fun a y => G a y * F y) :=
    hGm.mul (hF.comp measurable_snd)
  have hGi : Measurable fun y => ∫⁻ a, G a y ∂μ := hGm.lintegral_prod_left'
  rw [lintegral_map hF hm, lintegral_prod _ hFm.aemeasurable,
    lintegral_congr_ae (hinner F hF), lintegral_lintegral_swap hGF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hGi hF]
  refine lintegral_congr fun y => ?_
  exact lintegral_mul_const (F y) (Measurable.of_uncurry_right hGm)

end ProbabilityTheory
