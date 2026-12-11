/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Gluing two independent copies of a product measure along a set of coordinates

Two independent vectors `x, y` with the product law `ν^ι` can be glued into one vector that
takes the coordinates of `y` on a set `J` and those of `x` elsewhere: the glued vector again has
the law `ν^ι`.  This is the model-free form of the "doubling trick" for coordinates that enter an
energy in two separate blocks.

* `MeasureTheory.measurePreserving_prod_pi_piecewise`: the gluing map is measure preserving from
  `ν^ι ⊗ ν^ι` to `ν^ι`;
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Gluing two independent product vectors.** The vector taking the coordinates of `x.2` on `J`
and those of `x.1` elsewhere has the law `ν^ι` when `(x.1, x.2) ∼ ν^ι ⊗ ν^ι`. -/
theorem measurePreserving_prod_pi_piecewise {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (J : Finset ι) [DecidablePred (· ∈ J)] :
    MeasurePreserving (fun x : (ι → Ξ) × (ι → Ξ) => fun i => if i ∈ J then x.2 i else x.1 i)
      ((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν))
      (Measure.pi fun _ : ι => ν) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow Ξ Ξ ι (fun _ => ν) (fun _ => ν)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow Ξ Ξ ι)
  have h2 : MeasurePreserving (fun (a : ι → Ξ × Ξ) i => if i ∈ J then (a i).2 else (a i).1)
      (Measure.pi fun _ : ι => ν.prod ν) (Measure.pi fun _ : ι => ν) :=
    measurePreserving_pi (fun _ : ι => ν.prod ν) (fun _ : ι => ν)
      (f := fun i (p : Ξ × Ξ) => if i ∈ J then p.2 else p.1) fun i => by
        by_cases hi : i ∈ J
        · simpa only [hi, ite_true] using measurePreserving_snd (μ := ν) (ν := ν)
        · simpa only [hi, ite_false] using measurePreserving_fst (μ := ν) (ν := ν)
  exact h2.comp h1

end MeasureTheory
