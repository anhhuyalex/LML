/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# A countable union has at most the measure of its finite parts

## Main results

* `MeasureTheory.measure_iUnion_le_of_forall_finset`: a bound for all finite unions of a countable
  family of sets holds for the whole union. The sets need not be measurable.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- If all finite unions of a countable family of sets have measure at most `p`, then so has the
union of the family. The sets need not be measurable. -/
theorem measure_iUnion_le_of_forall_finset {Ω T : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Countable T] {A : T → Set Ω} {p : ℝ≥0∞}
    (h : ∀ F : Finset T, μ (⋃ t ∈ F, A t) ≤ p) : μ (⋃ t, A t) ≤ p := by
  rw [iUnion_eq_iUnion_finset, Directed.measure_iUnion]
  · exact iSup_le h
  · exact directed_of_isDirected_le fun F G hFG ↦ biUnion_subset_biUnion_left hFG

end MeasureTheory
