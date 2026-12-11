/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ProductMeasure

/-!
# Marginals of an i.i.d. family along an injection

Restricting the i.i.d. family `infinitePi (fun _ : ι => ν)` along an injective reindexing
`f : α → ι` gives the i.i.d. family indexed by `α`. (The finite-index case is
`measurePreserving_restrict_infinitePi` in `ExchangeableMixture.lean`.)
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {ι α T : Type*} [MeasurableSpace T]

/-- **Marginal of an i.i.d. family along an injection.** Restricting `infinitePi (fun _ : ι => ν)`
along an injective reindexing `f : α → ι` gives `infinitePi (fun _ : α => ν)`. -/
theorem map_infinitePi_comp_injective (ν : Measure T) [IsProbabilityMeasure ν] {f : α → ι}
    (hf : Function.Injective f) :
    (infinitePi fun _ : ι => ν).map (fun ω a => ω (f a)) = infinitePi fun _ : α => ν := by
  classical
  refine eq_infinitePi (fun _ : α => ν) fun s t ht => ?_
  have hm : Measurable fun (ω : ι → T) (a : α) => ω (f a) := by fun_prop
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun (ω : ι → T) (a : α) => ω (f a)) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.image f)) (Function.extend f t (fun _ => Set.univ)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h i ⟨a, ha, rfl⟩
      rw [hf.extend_apply]; exact h a ha
    · intro h a ha
      have := h (f a) ⟨a, ha, rfl⟩
      rwa [hf.extend_apply] at this
  rw [hpre, infinitePi_pi (μ := fun _ : ι => ν) (s := s.image f)
    (t := Function.extend f t (fun _ => Set.univ)) (fun i hi => ?_),
    Finset.prod_image (fun a _ b _ h => hf h)]
  · exact Finset.prod_congr rfl fun a _ => by rw [hf.extend_apply]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    rw [hf.extend_apply]; exact ht a

end MeasureTheory.Measure
