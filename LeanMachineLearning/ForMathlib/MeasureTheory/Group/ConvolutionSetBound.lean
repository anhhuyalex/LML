/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Lower bound of a convolution on a set containing a sumset

* `MeasureTheory.Measure.measure_mul_measure_le_conv`: if `a + b ∈ C` for all `a ∈ A`, `b ∈ B`,
  then `μ A * ν B ≤ (μ ∗ ν) C`. No measurability of the sets is needed.
-/

@[expose] public section

open MeasureTheory Measure

namespace MeasureTheory.Measure

/-- **Mass of a sumset under a convolution.** If `A + B ⊆ C` then `μ A * ν B ≤ (μ ∗ ν) C`, for
s-finite measures on a measurable additive monoid with measurable addition. -/
theorem measure_mul_measure_le_conv {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite μ] [SFinite ν] {A B C : Set M}
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) : μ A * ν B ≤ (μ ∗ ν) C := by
  rw [← Measure.prod_prod]
  refine le_trans (measure_mono (t := (fun x : M × M => x.1 + x.2) ⁻¹' C) ?_)
    (Measure.le_map_apply (by fun_prop) C)
  exact fun p hp => h _ hp.1 _ hp.2

end MeasureTheory.Measure
