/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Masses of the fibres of a map into a countable space

For a finite measure `μ` and a measurable map `a` into a countable space with measurable
singletons, the real masses `μ.real (a ⁻¹' {i})` of the fibres form a series with sum
`μ.real univ`. This is the real-valued form of Tau Ceti's
`MeasureTheory.tsum_measure_preimage_singleton_eq_measure_univ`. For `a = id` it says that the
masses of the points of a countable space add up to the total mass.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- The real masses of the fibres of a measurable map into a countable space with measurable
singletons add up to the total mass of a finite measure. -/
theorem hasSum_measureReal_preimage_singleton {α ι : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] (μ : Measure α)
    [IsFiniteMeasure μ] {a : α → ι} (ha : Measurable a) :
    HasSum (fun i => μ.real (a ⁻¹' {i})) (μ.real univ) := by
  have h := tsum_measure_preimage_singleton_eq_measure_univ (μ := μ) ha
  have h2 := ENNReal.hasSum_toReal (f := fun i => μ (a ⁻¹' {i})) (h ▸ measure_ne_top μ _)
  rwa [← ENNReal.tsum_toReal_eq fun i => measure_ne_top μ _, h] at h2

end MeasureTheory
