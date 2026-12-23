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
* `MeasureTheory.measurePreserving_prod_pi_map`: the general form, where the coordinates `x i` and
  `y i` are combined by a measure preserving map that depends on `i`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Combining two independent product vectors coordinate by coordinate.** If `f i` maps
`μ i ⊗ ν i` to `ρ i` for every `i`, then `(x, y) ↦ (f i (x i, y i))ᵢ` maps the product of the two
product measures to the product of the `ρ i`. -/
theorem measurePreserving_prod_pi_map {ι X Y : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace Y] {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)] {μ : ι → Measure X}
    {ν : ι → Measure Y} {ρ : ∀ i, Measure (Z i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (ρ i)] {f : ∀ i, X × Y → Z i}
    (hf : ∀ i, MeasurePreserving (f i) ((μ i).prod (ν i)) (ρ i)) :
    MeasurePreserving (fun x : (ι → X) × (ι → Y) => fun i => f i (x.1 i, x.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi ρ) :=
  (measurePreserving_pi _ _ hf).comp ((measurePreserving_arrowProdEquivProdArrow X Y ι μ ν).symm
    (MeasurableEquiv.arrowProdEquivProdArrow X Y ι))

/-- **Gluing two independent product vectors.** The vector taking the coordinates of `x.2` on `J`
and those of `x.1` elsewhere has the law `ν^ι` when `(x.1, x.2) ∼ ν^ι ⊗ ν^ι`. -/
theorem measurePreserving_prod_pi_piecewise {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (J : Finset ι) [DecidablePred (· ∈ J)] :
    MeasurePreserving (fun x : (ι → Ξ) × (ι → Ξ) => fun i => if i ∈ J then x.2 i else x.1 i)
      ((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν))
      (Measure.pi fun _ : ι => ν) := by
  refine measurePreserving_prod_pi_map (f := fun i (p : Ξ × Ξ) => if i ∈ J then p.2 else p.1)
    fun i => ?_
  by_cases hi : i ∈ J
  · simpa only [hi, ite_true] using measurePreserving_snd (μ := ν) (ν := ν)
  · simpa only [hi, ite_false] using measurePreserving_fst (μ := ν) (ν := ν)

end MeasureTheory
