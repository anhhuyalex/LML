/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Lower bound of a convolution on a set containing a sumset

* `MeasureTheory.Measure.measure_mul_measure_le_conv`: if `a + b ∈ C` for all `a ∈ A`, `b ∈ B`,
  then `μ A * ν B ≤ (μ ∗ ν) C`. No measurability of the sets is needed.
* `MeasureTheory.Measure.measureReal_conv_compl_le`: for probability measures, the complement of
  `C` has `(μ ∗ ν)`-mass at most `μ Aᶜ + ν Bᶜ`.
-/

@[expose] public section

open MeasureTheory Measure

namespace MeasureTheory.Measure

/-- **Mass of a sumset under a convolution.** If `A + B ⊆ C` then `μ A * ν B ≤ (μ ∗ ν) C`, for
measures on a measurable additive monoid with measurable addition (`ν` s-finite). -/
theorem measure_mul_measure_le_conv {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite ν] {A B C : Set M}
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) : μ A * ν B ≤ (μ ∗ ν) C := by
  rw [← Measure.prod_prod]
  refine le_trans (measure_mono (t := (fun x : M × M => x.1 + x.2) ⁻¹' C) ?_)
    (Measure.le_map_apply (by fun_prop) C)
  exact fun p hp => h _ hp.1 _ hp.2

/-- **Real-valued mass of a sumset.** For finite measures, if `A + B ⊆ C` and `c ≤ ν.real B` with
`c > 0`, then `μ.real A ≤ c⁻¹ (μ ∗ ν).real C`. -/
theorem measureReal_le_inv_mul_measureReal_conv {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B C : Set M} (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) {c : ℝ} (hc : 0 < c)
    (hB : c ≤ ν.real B) : μ.real A ≤ c⁻¹ * (μ ∗ ν).real C := by
  have h1 : μ.real A * ν.real B ≤ (μ ∗ ν).real C := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mul_measure_le_conv μ ν h)
    simpa [Measure.real, ENNReal.toReal_mul] using this
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left hB ENNReal.toReal_nonneg).trans h1

/-- **Tail of a convolution.** For probability measures, if `A + B ⊆ C` with `A, B, C` measurable,
then `(μ ∗ ν) Cᶜ ≤ μ Aᶜ + ν Bᶜ`. For balls this says that `μ ∗ ν` is concentrated on the sum of
the balls on which `μ` and `ν` concentrate. -/
theorem measureReal_conv_compl_le {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B C : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) : (μ ∗ ν).real Cᶜ ≤ μ.real Aᶜ + ν.real Bᶜ := by
  have h1 : μ.real A * ν.real B ≤ (μ ∗ ν).real C := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mul_measure_le_conv μ ν h)
    simpa [Measure.real, ENNReal.toReal_mul] using this
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hC]
  have hA0 : μ.real A ≤ 1 := measureReal_le_one
  have hB0 : ν.real B ≤ 1 := measureReal_le_one
  nlinarith [measureReal_nonneg (μ := μ) (s := A), measureReal_nonneg (μ := ν) (s := B)]

end MeasureTheory.Measure
