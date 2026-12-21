/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The exponent zero for finite measures

Mathlib's `MemLp f 0 μ` asks for `f` to be almost everywhere strongly measurable and for its
support to have finite measure (`MeasureTheory.memLp_zero_iff`). Under a finite measure the second
condition is automatic.

* `MeasureTheory.AEStronglyMeasurable.memLp_zero`: under a finite measure, every almost everywhere
  strongly measurable function lies in `L⁰`.
-/

@[expose] public section

namespace MeasureTheory

/-- Under a finite measure, every almost everywhere strongly measurable function lies in `L⁰`:
its support has finite measure because the whole space does. -/
theorem AEStronglyMeasurable.memLp_zero {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [ENorm ε] [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) : MemLp f 0 μ :=
  memLp_zero_iff.2 ⟨hf, measure_lt_top μ _⟩

end MeasureTheory
