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
(`MeasureTheory.integral_count_withDensity_ofReal`), which is a finite sum on a finite space
(`MeasureTheory.integral_count_withDensity_fintype`), and against the counting measure of a finite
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

/-- On a finite space the integral against the counting measure with finite weights `G` is the
finite sum with the weights `G`. -/
theorem integral_count_withDensity_fintype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {G : α → ENNReal}
    (hG : ∀ a, G a ≠ ⊤) (f : α → E) :
    ∫ a, f a ∂(Measure.count.withDensity G) = ∑ a, (G a).toReal • f a := by
  have : IsFiniteMeasure (Measure.count.withDensity G) := isFiniteMeasure_withDensity (by
    rw [lintegral_count, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun a _ => hG a)
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : Measure.count.withDensity G {a} = G a := by
    rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
      Measure.count_singleton, mul_one]
  rw [measureReal_def, h]

/-- Integration against the counting measure on a finite space is the finite sum. -/
theorem lintegral_count_fintype [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
    (f : α → ENNReal) : ∫⁻ a, f a ∂Measure.count = ∑ a, f a := by
  rw [lintegral_count, tsum_fintype]

end MeasureTheory
