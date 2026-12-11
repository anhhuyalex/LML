/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The marginal of a product measure along an injection of the index set

Restricting a vector with law `⊗_{k : R'} μ k` to the coordinates `ρ r` (`ρ` injective) gives the
law `⊗_{r : R} μ (ρ r)`. (For identical coordinate laws this is
`MeasureTheory.measurePreserving_pi_comp_injective`.)
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Marginal of a product of probability measures along an injection:** restricting a vector with
independent coordinates of laws `μ k` (`k : R'`) to the coordinates `ρ r` (`ρ` injective) gives
independent coordinates of laws `μ (ρ r)`. -/
theorem measurePreserving_pi_comp_injective_of_ne {R R' X : Type*} [Fintype R] [Fintype R']
    [MeasurableSpace X] (μ : R' → Measure X) [∀ k, IsProbabilityMeasure (μ k)] {ρ : R → R'}
    (hρ : Function.Injective ρ) :
    MeasurePreserving (fun (τ : R' → X) (r : R) => τ (ρ r)) (Measure.pi μ)
      (Measure.pi fun r : R => μ (ρ r)) := by
  classical
  refine ⟨by fun_prop, ?_⟩
  refine (Measure.pi_eq (μ := fun r : R => μ (ρ r))
    (μ' := Measure.map _ (Measure.pi μ)) fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (τ : R' → X) (r : R) => τ (ρ r)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (Function.extend ρ s (fun _ => Set.univ)) := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h r'
      by_cases hr : ∃ r, ρ r = r'
      · obtain ⟨r, rfl⟩ := hr
        rw [hρ.extend_apply]
        exact h r
      · rw [Function.extend_apply' _ _ _ hr]
        trivial
    · intro h r
      have := h (ρ r)
      rwa [hρ.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  have hone : ∀ r' ∉ Finset.univ.image ρ,
      μ r' (Function.extend ρ s (fun _ => Set.univ) r') = 1 := by
    intro r' hr
    rw [Function.extend_apply' _ _ _ (by simpa using hr)]
    simp
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ρ)) (fun x _ hx => hone x hx),
    Finset.prod_image (fun a _ b _ h => hρ h)]
  simp [hρ.extend_apply]

end MeasureTheory
