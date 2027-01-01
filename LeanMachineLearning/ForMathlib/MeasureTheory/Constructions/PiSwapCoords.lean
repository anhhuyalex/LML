/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Pi.SwapCoords

/-!
# Random exchanges of the coordinates of two samples

If two independent samples have the same law, then the law of the pair does not change if the
samples are exchanged at a set of indices. So the mean of a function of the pair is the mean of its
average over a random set of indices.

## Main results

* `MeasureTheory.lintegral_lintegral_swapCoords`
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {ι Z : Type*} [Fintype ι] [MeasurableSpace Z]

/-- The mean of a function of two samples is the mean of its averages over random exchanges. -/
theorem lintegral_lintegral_swapCoords (μ : ι → Measure Z) [∀ i, SigmaFinite (μ i)]
    {h : (ι → Z) × (ι → Z) → ℝ≥0∞} (hh : Measurable h)
    (Q : Measure (ι → Bool)) [IsProbabilityMeasure Q] :
    ∫⁻ p, ∫⁻ σ, h (swapCoords σ p) ∂Q ∂(Measure.pi μ).prod (Measure.pi μ) =
      ∫⁻ p, h p ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have hm : Measurable fun q : ((ι → Z) × (ι → Z)) × (ι → Bool) ↦ h (swapCoords q.2 q.1) :=
    measurable_from_prod_countable_left fun σ ↦ hh.comp (measurable_swapCoords σ)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 (σ : ι → Bool) : ∫⁻ p, h (swapCoords σ p) ∂(Measure.pi μ).prod (Measure.pi μ) =
      ∫⁻ p, h p ∂(Measure.pi μ).prod (Measure.pi μ) := by
    simpa only [coe_swapCoordsEquiv] using
      (measurePreserving_swapCoordsEquiv μ σ).lintegral_comp hh
  simp [h1]

end MeasureTheory
