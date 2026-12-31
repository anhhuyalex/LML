/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The integral of a supremum over a countable set of indices

By monotone convergence, the integral of the supremum of countably many functions is the supremum
of the integrals of the finite suprema.

## Main results

* `MeasureTheory.lintegral_iSup_eq_iSup_finset`: for a countable index type.
* `MeasureTheory.lintegral_biSup_le_of_forall_finset`: a bound for all finite subsets of a countable
  set of indices is a bound for the set.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : ι → Ω → ℝ≥0∞}

/-- **Monotone convergence for a countable supremum**: the integral is the supremum of the integrals
of the suprema over the finite sets of indices. -/
theorem lintegral_iSup_eq_iSup_finset [Countable ι] (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ ω, ⨆ i, f i ω ∂μ = ⨆ F : Finset ι, ∫⁻ ω, ⨆ i ∈ F, f i ω ∂μ := by
  classical
  simp only [iSup_eq_iSup_finset fun i ↦ f i _]
  refine lintegral_iSup_directed
    (fun F ↦ AEMeasurable.biSup (F : Set ι) F.countable_toSet fun i _ ↦ hf i) fun F G ↦ ?_
  exact ⟨F ∪ G, fun ω ↦ biSup_mono fun i hi ↦ Finset.mem_union_left _ hi,
    fun ω ↦ biSup_mono fun i hi ↦ Finset.mem_union_right _ hi⟩

/-- A bound for the integrals of the suprema over the finite subsets of a countable set of indices
is a bound for the supremum over the set. -/
theorem lintegral_biSup_le_of_forall_finset {s : Set ι} (hs : s.Countable)
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {c : ℝ≥0∞}
    (h : ∀ F : Finset ι, (F : Set ι) ⊆ s → ∫⁻ ω, ⨆ i ∈ F, f i ω ∂μ ≤ c) :
    ∫⁻ ω, ⨆ i ∈ s, f i ω ∂μ ≤ c := by
  have := hs.to_subtype
  simp only [iSup_subtype' (p := (· ∈ s)) (f := fun i _ ↦ f i _)]
  rw [lintegral_iSup_eq_iSup_finset fun i : s ↦ hf i i.property]
  refine iSup_le fun F ↦ le_trans (le_of_eq ?_) (h (F.map (Function.Embedding.subtype _)) ?_)
  · simp [iSup_subtype]
  · simp

end MeasureTheory
