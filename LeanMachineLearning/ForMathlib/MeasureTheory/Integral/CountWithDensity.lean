/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Integration against a weighted counting measure

On a countable space the measure with weights `G a` is `count.withDensity G`, and integration
against it is the series `∑' a, G a • f a`
(`MeasureTheory.integral_count_withDensity_ofReal`), and against the counting measure of a finite
space it is the finite sum (`MeasureTheory.lintegral_count_fintype`).
-/

@[expose] public section

namespace MeasureTheory

variable {α : Type*}

/-- Integration against the measure `∑ₐ G(a) δₐ` on a countable space is summation with the weights
`G`. -/
theorem integral_count_withDensity_ofReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {G : α → ℝ} (hG : ∀ a, 0 ≤ G a) {f : α → E}
    (hf : Integrable f (Measure.count.withDensity fun a => ENNReal.ofReal (G a))) :
    ∫ a, f a ∂(Measure.count.withDensity fun a => ENNReal.ofReal (G a)) = ∑' a, G a • f a := by
  rw [integral_countable hf]
  refine tsum_congr fun a => ?_
  rw [measureReal_def, withDensity_apply _ (measurableSet_singleton a)]
  simp [Measure.restrict_singleton, hG a]

/-- Integration against the counting measure on a finite space is the finite sum. -/
theorem lintegral_count_fintype [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
    (f : α → ENNReal) : ∫⁻ a, f a ∂Measure.count = ∑ a, f a := by
  rw [lintegral_count, tsum_fintype]

end MeasureTheory
