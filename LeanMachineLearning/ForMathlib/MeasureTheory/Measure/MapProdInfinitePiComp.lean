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

## Main results

* `MeasureTheory.Measure.map_prod_infinitePi_comp`.
* `MeasureTheory.Measure.map_prod_prod_comp_fst`: a function of the first two factors of a triple
  product does not see the third, which is a probability measure.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {A S T κ : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace T]

/-- **Applying a measurable map to every sample of `μ ⊗ ν^{⊗ κ}`** gives `μ ⊗ (ν.map f)^{⊗ κ}`. -/
theorem map_prod_infinitePi_comp (μ : Measure A) (ν : Measure S)
    [IsProbabilityMeasure ν] {f : S → T} (hf : Measurable f) :
    (μ.prod (Measure.infinitePi fun _ : κ => ν)).map (Prod.map id (f ∘ ·)) =
      μ.prod (Measure.infinitePi fun _ : κ => ν.map f) := by
  rw [← Measure.map_prod_map _ _ measurable_id
    (by fun_prop : Measurable fun x : κ → S => f ∘ x), Measure.map_id]
  exact congrArg (Measure.prod μ) (Measure.infinitePi_map_pi (μ := fun _ : κ => ν) (fun _ => hf))

/-- **A function of the first two factors of a product of three measures** does not see the third,
a probability measure. -/
theorem map_prod_prod_comp_fst {D : Type*} [MeasurableSpace D] (μ : Measure A)
    (ν : Measure S) [SFinite ν] (ρ : Measure T) [IsProbabilityMeasure ρ] {F : A × S → D}
    (hF : Measurable F) :
    (μ.prod (ν.prod ρ)).map (fun p => F (p.1, p.2.1)) = (μ.prod ν).map F := by
  have h1 := Measure.map_prod_map μ (ν.prod ρ) measurable_id measurable_fst
  rw [Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] at h1
  have hf : Measurable (Prod.map id (Prod.fst : S × T → S) : A × S × T → A × S) :=
    measurable_id.prodMap measurable_fst
  calc (μ.prod (ν.prod ρ)).map (fun p => F (p.1, p.2.1))
      = ((μ.prod (ν.prod ρ)).map (Prod.map id Prod.fst)).map F := (Measure.map_map hF hf).symm
    _ = (μ.prod ν).map F := by rw [h1]

end MeasureTheory.Measure
