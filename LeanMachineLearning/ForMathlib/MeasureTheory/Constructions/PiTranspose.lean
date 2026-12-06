/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi

/-! # Transposing an iterated product measure

* `measurePreserving_pi_pi_swap`: for finite index types `ι`, `κ` and σ-finite measures
  `μ i k`, transposition `W ↦ (k ↦ i ↦ W i k)` maps `∏ᵢ ∏ₖ μ i k` to `∏ₖ ∏ᵢ μ i k`. For an i.i.d.
  family this says that the transpose of a random matrix with i.i.d. entries has i.i.d. entries.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Transposition preserves iterated product measures.** For finite index types and σ-finite
coordinate measures `μ i k`, the map `W ↦ (k ↦ i ↦ W i k)` sends `∏ᵢ ∏ₖ μ i k` to
`∏ₖ ∏ᵢ μ i k`. Proof: uncurry, reindex the pair along `ι × κ ≃ κ × ι`, curry again. -/
theorem measurePreserving_pi_pi_swap {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : ι → κ → Measure X) [∀ i k, SigmaFinite (μ i k)] :
    MeasurePreserving (fun (W : ι → κ → X) (k : κ) (i : ι) => W i k)
      (Measure.pi fun i : ι => Measure.pi (μ i))
      (Measure.pi fun k : κ => Measure.pi fun i => μ i k) := by
  have h1 := measurePreserving_curry_symm μ
  have h2 := measurePreserving_piCongrLeft (α := fun _ : κ × ι => X)
    (fun x : κ × ι => μ x.2 x.1) (Equiv.prodComm ι κ)
  have h3 := MeasurePreserving.symm _ (measurePreserving_curry_symm fun (k : κ) (i : ι) => μ i k)
  convert h3.comp (h2.comp h1) using 1
  funext W k i
  change W i k = (Equiv.piCongrLeft (fun _ : κ × ι => X) (Equiv.prodComm ι κ)
    (Function.uncurry W)) (k, i)
  rw [show ((k, i) : κ × ι) = Equiv.prodComm ι κ (i, k) from rfl, Equiv.piCongrLeft_apply_apply]
  rfl

end MeasureTheory
