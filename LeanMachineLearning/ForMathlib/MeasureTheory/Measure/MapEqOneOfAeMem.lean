/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The law of a random variable that takes its values in a set

If `f` takes its values in the measurable set `s` almost surely, then the law of `f` gives the mass
`1` to `s`.
-/

@[expose] public section

namespace MeasureTheory

/-- If `f ω ∈ s` for `μ`-almost every `ω`, then the law of `f` is carried by `s`. -/
theorem map_eq_one_of_ae_mem {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → α} (hf : AEMeasurable f μ) {s : Set α} (hs : MeasurableSet s)
    (h : ∀ᵐ ω ∂μ, f ω ∈ s) : μ.map f s = 1 := by
  rw [Measure.map_apply_of_aemeasurable hf hs]
  exact (prob_compl_eq_zero_iff₀ (hf.nullMeasurableSet_preimage hs)).1 h

end MeasureTheory
