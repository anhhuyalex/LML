/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coordinates of a product measure lie in a full-measure set

If a probability measure `μ` gives mass one to a set `s`, then almost every point of a finite
product `⊗_i μ` has all its coordinates in `s`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

/-- **Almost every point of `⊗_i μ` has all its coordinates in a full-measure set.** -/
theorem ae_forall_mem_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s) (hμ : μ s = 1) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => μ), ∀ i, y i ∈ s := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂μ, x ∈ s := ae_iff.2 ((prob_compl_eq_zero_iff hs).2 hμ)
  exact (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae
    (p := fun x : X => x ∈ s) h

end MeasureTheory.Measure
