/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Almost everywhere strong measurability of finite suprema

## Main results

* `Finset.aestronglyMeasurable_sup'`, `Finset.aestronglyMeasurable_fun_sup'`: the supremum of a
  nonempty finite family of almost everywhere strongly measurable functions.
-/

public section

open MeasureTheory

variable {α β ι : Type*} {m : MeasurableSpace α} {μ : Measure α} [TopologicalSpace β]
  [SemilatticeSup β] [ContinuousSup β] {s : Finset ι} {f : ι → α → β}

/-- The supremum of a nonempty finite family of almost everywhere strongly measurable functions is
almost everywhere strongly measurable. -/
theorem Finset.aestronglyMeasurable_sup' (hs : s.Nonempty)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) : AEStronglyMeasurable (s.sup' hs f) μ :=
  s.sup'_induction hs f (p := (AEStronglyMeasurable · μ)) (fun _ h _ h' => h.sup h') hf

/-- The pointwise form of `Finset.aestronglyMeasurable_sup'`. -/
theorem Finset.aestronglyMeasurable_fun_sup' (hs : s.Nonempty)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => s.sup' hs fun i => f i x) μ := by
  simpa only [← Finset.sup'_apply hs f] using Finset.aestronglyMeasurable_sup' hs hf
