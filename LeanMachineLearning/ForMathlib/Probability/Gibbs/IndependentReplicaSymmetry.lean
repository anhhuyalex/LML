/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Symmetries of the energy that act on each replica separately

Let `E` be an energy on a finite set, and let `T r` be a permutation of this set for every replica
`r` that leaves `E` unchanged. The replicas are independent under the product of the Gibbs measures,
so an average does not change if `T r` is applied to the replica `r`, with a different permutation
for each replica. For an even energy, one can change the sign of one replica only.

## Main results

* `MeasureTheory.integral_pi_count_tilted_comp_of_forall_eq`: the invariance of the averages.
* `MeasureTheory.ae_pi_count_tilted_iff`: under the product of the Gibbs measures, a property holds
  almost everywhere if and only if it holds for all configurations.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α R : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype R]
  {E : α → ℝ}

/-- **Independent symmetries of the replicas.** If each permutation `T r` preserves the energy, then
the average of a function of the replicas does not change if `T r` is applied to the replica `r`. -/
theorem integral_pi_count_tilted_comp_of_forall_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : R → Equiv.Perm α} (hT : ∀ r a, E (T r a) = E a) (Φ : (R → α) → F) :
    ∫ σ, Φ (fun r => T r (σ r)) ∂(Measure.pi fun _ : R => Measure.count.tilted E) =
      ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted E) := by
  have hG (r : R) : MeasurePreserving (T r) (Measure.count.tilted E) (Measure.count.tilted E) := by
    refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun a => ?_⟩
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton a),
      ← (T r).apply_symm_apply a, ← Set.image_singleton, (T r).injective.preimage_image]
    simp only [tilted_apply, Set.image_singleton, lintegral_singleton, hT, Measure.count_singleton]
  have hp := measurePreserving_pi (fun _ : R => Measure.count.tilted E)
    (fun _ => Measure.count.tilted E) hG
  let e : (R → α) ≃ᵐ (R → α) :=
    { toEquiv := Equiv.piCongrRight T
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  exact hp.integral_comp e.measurableEmbedding Φ

/-- Under the product of the Gibbs measures on a finite set, a property of the replicas holds almost
everywhere if and only if it holds for all configurations. -/
theorem ae_pi_count_tilted_iff {p : (R → α) → Prop} :
    (∀ᵐ σ ∂(Measure.pi fun _ : R => Measure.count.tilted E), p σ) ↔ ∀ σ, p σ := by
  refine ⟨fun h σ => by_contra fun hσ => ?_, ae_of_all _⟩
  have h0 := measure_mono_null (Set.singleton_subset_iff.2 hσ) h
  rw [Measure.pi_singleton] at h0
  obtain ⟨r, -, hr⟩ := Finset.prod_eq_zero_iff.1 h0
  simpa using absolutelyContinuous_tilted (μ := Measure.count) (f := E) .of_finite hr

end MeasureTheory
