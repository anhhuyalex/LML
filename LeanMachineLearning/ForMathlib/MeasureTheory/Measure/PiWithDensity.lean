/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Densities on finite product measures -/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- The finite product of measures with densities is the product measure weighted by the
product of the coordinate densities. Adapted from TauCeti's `pi_withDensity₀` in
`TauCeti/MeasureTheory/Measure/PiWithDensity.lean`. -/
theorem Measure.pi_withDensity_of_aemeasurable (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  have hbox (x : ∀ i, α i) :
      (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x =
        ∏ i, (s i).indicator (f i) (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (Set.mem_univ_pi.1 hx i) (f i)).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ := not_forall.1 fun h => hx (Set.mem_univ_pi.2 h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr hbox,
    lintegral_fintype_prod_eq_prod_of_aemeasurable μ fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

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
  rw [← Measure.pi_withDensity_of_aemeasurable μ fun i => ((ha i).pow_const z).aemeasurable,
    Measure.pi_map_pi fun i => (hf i).aemeasurable, Measure.pi_map_pi fun i =>
      (hf' i).aemeasurable]
  simp only [h]

end MeasureTheory
