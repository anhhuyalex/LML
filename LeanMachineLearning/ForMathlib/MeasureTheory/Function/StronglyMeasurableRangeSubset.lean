/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Strongly measurable versions with values in a given set

An almost everywhere strongly measurable function with almost all values in a set has a strongly
measurable version with all values in this set. So a statement on random vectors with almost sure
constraints follows from the statement with sure constraints.

## Main results

* `MeasureTheory.AEStronglyMeasurable.exists_ae_eq_range_subset`
-/

public section

open Set

namespace MeasureTheory

/-- If almost all values of an almost everywhere strongly measurable function are in the nonempty
set `s`, then the function agrees almost everywhere with a strongly measurable function with all
values in `s`. This is the version for strong measurability of
`AEMeasurable.exists_ae_eq_range_subset`. -/
theorem AEStronglyMeasurable.exists_ae_eq_range_subset {α W : Type*}
    {mα : MeasurableSpace α} {μ : Measure α} [TopologicalSpace W] {f : α → W}
    (hf : AEStronglyMeasurable f μ) {s : Set W} (hs : ∀ᵐ x ∂μ, f x ∈ s) (hne : s.Nonempty) :
    ∃ g, StronglyMeasurable g ∧ (∀ x, g x ∈ s) ∧ f =ᵐ[μ] g := by
  classical
  obtain ⟨u, hu, hum, hu0⟩ := exists_measurable_superset_of_null
    (show μ {x | ¬(f x = hf.mk f x ∧ f x ∈ s)} = 0 from hf.ae_eq_mk.and hs)
  refine ⟨u.piecewise (fun _ ↦ hne.some) (hf.mk f),
    stronglyMeasurable_const.piecewise hum hf.stronglyMeasurable_mk, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ u
    · simpa [hx] using hne.some_mem
    · have h := not_not.1 (notMem_subset hu hx)
      simpa [hx, ← h.1] using h.2
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hu0] with x hx
    simpa [hx] using (not_not.1 (notMem_subset hu hx)).1

end MeasureTheory
