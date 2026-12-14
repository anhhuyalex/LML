/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi

/-!
# Almost sure properties of the coordinates of an infinite product inside a product

In a product `A ⊗ B ⊗ μ^{⊗ι}` (a random parameter, a second independent family, and i.i.d.
coordinates), almost surely every coordinate of the last factor lies in a set of full `μ`-measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {ι W C D : Type*} [Countable ι] [MeasurableSpace W] [MeasurableSpace C]
  [MeasurableSpace D]

/-- Almost surely, every i.i.d. coordinate in the last factor of `A ⊗ B ⊗ μ^{⊗ι}` lies in a
measurable set `s` of full `μ`-measure. -/
theorem ae_forall_mem_prod_prod_infinitePi (A : Measure C) [IsProbabilityMeasure A]
    (B : Measure D) [IsProbabilityMeasure B] (μ : Measure W) [IsProbabilityMeasure μ] {s : Set W}
    (hs : MeasurableSet s) (hμ : μ s = 1) :
    ∀ᵐ p ∂A.prod (B.prod (infinitePi fun _ : ι => μ)), ∀ i, p.2.2 i ∈ s := by
  have hlaw : HasLaw (fun p : C × D × (ι → W) => p.2.2) (infinitePi fun _ : ι => μ)
      (A.prod (B.prod (infinitePi fun _ : ι => μ))) :=
    ⟨(measurable_snd.comp measurable_snd).aemeasurable,
      ((measurePreserving_snd (μ := B) (ν := infinitePi fun _ : ι => μ)).comp
        (measurePreserving_snd (μ := A) (ν := B.prod (infinitePi fun _ : ι => μ)))).map_eq⟩
  exact ae_all_mem_of_hasLaw_infinitePi hlaw hs ((prob_compl_eq_zero_iff hs).2 hμ)

end MeasureTheory.Measure
