/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Measures on a finite power of a linear order

* `MeasureTheory.Measure.pi_ext_Ici`: finite measures on `ι → E` of the same mass are equal if they
  agree on the sets `{x | ∀ i, t i ≤ x i}`.
-/

@[expose] public section

open MeasurableSpace Filter

namespace MeasureTheory

variable {E : Type*} [LinearOrder E] [TopologicalSpace E] [OrderTopology E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Finite measures of the same mass on a finite power of `E` agree if they agree on the sets
`{x | ∀ i, t i ≤ x i}`. -/
theorem Measure.pi_ext_Ici {ι : Type*} [Finite ι] {μ ν : Measure (ι → E)}
    [IsFiniteMeasure μ] (h : ∀ t : ι → E, μ (Set.Ici t) = ν (Set.Ici t))
    (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  cases isEmpty_or_nonempty E
  · cases isEmpty_or_nonempty ι
    · refine Measure.ext fun s _ => ?_
      rcases Set.eq_empty_or_nonempty s with rfl | hs
      · simp
      · obtain ⟨y, hy⟩ := hs
        rwa [show s = Set.univ from Set.eq_univ_of_forall fun x => by rwa [Subsingleton.elim x y]]
    · exact Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := exists_seq_tendsto (atBot : Filter E)
  have hspan : IsCountablySpanning (Set.range (Set.Ici : E → Set E)) :=
    ⟨fun m => Set.Ici (a m), fun m => ⟨_, rfl⟩, Set.eq_univ_of_forall fun x => Set.mem_iUnion.2
      (ha.eventually (eventually_le_atBot x)).exists⟩
  have hgen := generateFrom_pi_eq (fun _ : ι => hspan)
  rw [← borel_eq_generateFrom_Ici, ← BorelSpace.measurable_eq (X := E)] at hgen
  refine ext_of_generate_finite _ hgen (IsPiSystem.pi fun _ => isPiSystem_Ici) ?_ huniv
  rintro _ ⟨s, hs, rfl⟩
  choose t ht using fun i => hs i (Set.mem_univ i)
  have : Set.pi Set.univ s = Set.Ici t := by
    ext x
    simp [← ht, Pi.le_def]
  rw [this, h]

end MeasureTheory
