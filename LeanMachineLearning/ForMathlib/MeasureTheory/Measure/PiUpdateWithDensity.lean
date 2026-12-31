/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The law of one coordinate of a product measure with a density

If `σ` has law `Measure.pi μ` reweighted by a density `Φ`, the law of the coordinate `σ j` is the
`j`-th factor `μ j` reweighted by the integral of `Φ` over the other coordinates
(`map_eval_withDensity_pi`). This is the Fubini step behind "the density of the law of `σ₁` under
a Gibbs measure" (Talagrand, Lemma 6.7.4); it needs no integrability, as it is a statement about
lower integrals.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (j : ι)

/-- **Law of one coordinate of a product measure with a density.** The `j`-th coordinate of
`Measure.pi μ` reweighted by a measurable density `Φ` has law `μ j` reweighted by
`x ↦ ∫⁻ σ, Φ (update σ j x) ∂Measure.pi μ`, the integral of `Φ` over the other coordinates
(and, harmlessly, over the `j`-th, on which the integrand does not depend). -/
theorem map_eval_withDensity_pi [IsProbabilityMeasure (μ j)] {Φ : (∀ i, X i) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ((Measure.pi μ).withDensity Φ).map (fun σ => σ j) =
      (μ j).withDensity fun x => ∫⁻ σ, Φ (update σ j x) ∂Measure.pi μ := by
  have hu : Measurable fun p : (∀ i, X i) × X j => update p.1 j p.2 := measurable_update'
  ext S hS
  have hev : MeasurableSet ((fun σ : ∀ i, X i => σ j) ⁻¹' S) := (measurable_pi_apply j) hS
  rw [Measure.map_apply (measurable_pi_apply j) hS]
  simp only [withDensity_apply _ hev, withDensity_apply _ hS, ← lintegral_indicator hev,
    ← lintegral_indicator hS]
  have h1 : ((fun σ : ∀ i, X i => σ j) ⁻¹' S).indicator Φ =
      fun σ => (Set.indicator S (fun _ => (1 : ℝ≥0∞)) (σ j)) * Φ σ := by
    funext σ
    by_cases h : σ j ∈ S <;> simp [Set.indicator, h]
  rw [h1]
  have hm : ((Measure.pi μ).prod (μ j)).map (fun p : (∀ i, X i) × X j => update p.1 j p.2) =
      Measure.pi μ := by simpa using map_update_prod_pi μ j (μ j)
  have hg : Measurable fun σ : ∀ i, X i => S.indicator (fun _ => (1 : ℝ≥0∞)) (σ j) * Φ σ :=
    ((measurable_const.indicator hS).comp (measurable_pi_apply j)).mul hΦ
  calc ∫⁻ σ, S.indicator (fun _ => (1 : ℝ≥0∞)) (σ j) * Φ σ ∂Measure.pi μ
      = ∫⁻ p, S.indicator (fun _ => (1 : ℝ≥0∞)) p.2 * Φ (update p.1 j p.2)
          ∂(Measure.pi μ).prod (μ j) := by
        conv_lhs => rw [← hm]
        rw [lintegral_map hg hu]
        simp
    _ = ∫⁻ t, ∫⁻ σ, S.indicator (fun _ => (1 : ℝ≥0∞)) t * Φ (update σ j t) ∂Measure.pi μ ∂μ j := by
        rw [lintegral_prod_symm']
        exact ((measurable_const.indicator hS).comp measurable_snd).mul (hΦ.comp hu)
    _ = _ := by
        refine lintegral_congr fun t => ?_
        by_cases h : t ∈ S
        · simp [h]
        · simp [h]

end MeasureTheory
