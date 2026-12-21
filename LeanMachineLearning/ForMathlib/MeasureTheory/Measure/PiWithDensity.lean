/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Densities on finite product measures

The product of measures with densities is `Measure.pi_withDensity` (Statlib, re-exported here).
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **The image of a product of densities.** If each of finitely many probability measures `μ i`,
with the density `a i ^ z`, has the image of `μ' i` under `f' i` as image under `f i`, then the same
holds for the product measures and the product of the functions `a i`. -/
theorem Measure.map_pi_withDensity_prod_rpow {T S X : ι → Type*}
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (μ' i)] {z : ℝ} (hz : 0 ≤ z)
    {a : ∀ i, T i → ℝ≥0∞} (ha : ∀ i, Measurable (a i)) {f : ∀ i, T i → X i}
    (hf : ∀ i, Measurable (f i)) {f' : ∀ i, S i → X i} (hf' : ∀ i, Measurable (f' i))
    (h : ∀ i, ((μ i).withDensity fun t => a i t ^ z).map (f i) = (μ' i).map (f' i)) :
    ((Measure.pi μ).withDensity fun t => (∏ i, a i (t i)) ^ z).map (fun t i => f i (t i)) =
      (Measure.pi μ').map fun t i => f' i (t i) := by
  have hfin : ∀ i, IsFiniteMeasure ((μ i).withDensity fun t => a i t ^ z) := fun i => by
    refine ⟨?_⟩
    have := congrArg (fun m => m Set.univ) (h i)
    simp only [Measure.map_apply (hf i) .univ, Measure.map_apply (hf' i) .univ, Set.preimage_univ,
      measure_univ] at this
    exact this ▸ ENNReal.one_lt_top
  have : ∀ i, IsProbabilityMeasure ((μ' i).map (f' i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hf' i).aemeasurable).2 inferInstance
  have hσ : ∀ i, SigmaFinite (((μ i).withDensity fun t => a i t ^ z).map (f i)) := fun i =>
    h i ▸ inferInstance
  simp only [← ENNReal.prod_rpow_of_nonneg hz]
  rw [← Measure.pi_withDensity fun i => ((ha i).pow_const z).aemeasurable,
    Measure.pi_map_pi fun i => (hf i).aemeasurable, Measure.pi_map_pi fun i =>
      (hf' i).aemeasurable]
  simp only [h]

end MeasureTheory
