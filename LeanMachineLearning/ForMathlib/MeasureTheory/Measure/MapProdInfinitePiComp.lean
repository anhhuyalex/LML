/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ProductMeasure

/-!
# Applying a map to every sample of an i.i.d. sequence

The image of `μ ⊗ ν^{⊗ κ}` under `Prod.map id (f ∘ ·)`, which applies `f` to every coordinate of
the i.i.d. part, is `μ ⊗ (ν.map f)^{⊗ κ}`.

## Main result

* `MeasureTheory.Measure.map_prod_infinitePi_comp`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {A S T κ : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace T]

/-- **Applying a measurable map to every sample of `μ ⊗ ν^{⊗ κ}`** gives `μ ⊗ (ν.map f)^{⊗ κ}`. -/
theorem map_prod_infinitePi_comp (μ : Measure A) [SFinite μ] (ν : Measure S)
    [IsProbabilityMeasure ν] {f : S → T} (hf : Measurable f) :
    (μ.prod (Measure.infinitePi fun _ : κ => ν)).map (Prod.map id (f ∘ ·)) =
      μ.prod (Measure.infinitePi fun _ : κ => ν.map f) := by
  rw [← Measure.map_prod_map _ _ measurable_id
    (by fun_prop : Measurable fun x : κ → S => f ∘ x), Measure.map_id]
  exact congrArg (Measure.prod μ) (Measure.infinitePi_map_pi (μ := fun _ : κ => ν) (fun _ => hf))

end MeasureTheory.Measure
