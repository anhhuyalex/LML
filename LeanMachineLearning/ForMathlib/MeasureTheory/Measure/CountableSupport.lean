/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Measures carried by a countable set

A measure carried by a countable set `s` is carried by the atoms in `s`, the points `x ∈ s` with
`μ {x} ≠ 0`: the other points of `s` form a countable union of null singletons. No measurability
of singletons is needed.
-/

@[expose] public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- **A measure carried by a countable set is carried by its atoms in that set.** -/
theorem ae_mem_and_measure_singleton_ne_zero (hs : s.Countable) (h : ∀ᵐ x ∂μ, x ∈ s) :
    ∀ᵐ x ∂μ, x ∈ s ∧ μ {x} ≠ 0 := by
  have hnull : μ {x | x ∈ s ∧ μ {x} = 0} = 0 := by
    rw [← Set.biUnion_of_singleton {x | x ∈ s ∧ μ {x} = 0},
      measure_biUnion_null_iff (hs.mono (Set.sep_subset _ _))]
    exact fun x hx => hx.2
  filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
  exact ⟨hx, fun h0 => hx' ⟨hx, h0⟩⟩

end MeasureTheory
