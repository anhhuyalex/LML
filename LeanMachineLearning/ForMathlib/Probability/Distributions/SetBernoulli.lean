/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Relabelling the points of a random subset

## Main results

* `ProbabilityTheory.map_image_setBernoulli`: the image of the random subset of `u` under a
  bijection `e` is the random subset of `e '' u` with the same parameter.
-/

public section

open MeasureTheory MeasureTheory.Measure unitInterval

namespace ProbabilityTheory

/-- The image of the random subset of `u` under a bijection `e` is the random subset of `e '' u`
with the same parameter. -/
theorem map_image_setBernoulli {ι κ : Type*} (e : ι ≃ κ) (u : Set ι) (p : I) :
    (setBer(u, p)).map (Set.image e) = setBer(e '' u, p) := by
  have he : Measurable (Set.image e : Set ι → Set κ) := by
    refine measurable_set_iff.2 fun k => ?_
    simp only [e.image_eq_preimage_symm, Set.mem_preimage]
    exact measurable_set_mem _
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    ← infinitePi_map_piCongrLeft (fun k => Ber(k ∈ e '' u, False, p)) e]
  rw [Measure.map_map he (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [e.injective.mem_set_image]
  refine congrArg₂ Measure.map (funext fun P => Set.ext fun k => ?_) rfl
  obtain ⟨i, rfl⟩ := e.surjective k
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

end ProbabilityTheory
