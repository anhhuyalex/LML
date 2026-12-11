/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Invariance of the law of a random function under a precomposition

A random function `θ : T → (S → β)` has a law `ν.map θ` on the space `S → β` of functions. If the
law of the precomposed function `t ↦ θ t ∘ φ` is the same, then the precomposition `f ↦ f ∘ φ` is a
measure-preserving map of the function space for the law `ν.map θ`. This turns the *function-law*
form of a symmetry of a random function (`ν.map (fun t s => θ t (φ s)) = ν.map θ`) into the
*coupling* form (a measure-preserving map `e` of the parameter space with
`θ (e t) = θ t ∘ φ`) on the canonical model `T' = S → β`, `ν' = ν.map θ`, `θ' = id`.

## Main result

* `MeasureTheory.measurePreserving_precomp_map_of_map_eq`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {T S β : Type*} [MeasurableSpace T] [MeasurableSpace β]

/-- **The function-law form of a symmetry gives the coupling form on the canonical model.** If the
random function `θ` and its precomposition `t ↦ θ t ∘ φ` have the same law, then
`f ↦ f ∘ φ` preserves the law `ν.map θ` of `θ` on the function space; for the identity `θ' = id` on
the function space, `θ' (f ∘ φ) = θ' f ∘ φ` holds definitionally. -/
theorem measurePreserving_precomp_map_of_map_eq {ν : Measure T} {θ : T → S → β}
    (hθ : AEMeasurable θ ν) (φ : S → S)
    (h : ν.map (fun t s => θ t (φ s)) = ν.map θ) :
    MeasurePreserving (fun (f : S → β) s => f (φ s)) (ν.map θ) (ν.map θ) := by
  have hm : Measurable fun (f : S → β) s => f (φ s) :=
    measurable_pi_iff.2 fun s => measurable_pi_apply (φ s)
  refine ⟨hm, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hθ]
  exact h

end MeasureTheory
