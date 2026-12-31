/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Combining two independent product vectors coordinate by coordinate

`MeasureTheory.measurePreserving_prod_pi_map`: two independent vectors `x`, `y` with product laws
are combined into one vector, whose coordinate `i` is a measure preserving function of `(x i, y i)`.
The function may depend on `i`. The case where each coordinate is taken from `x` or from `y` is
`TauCeti.measurePreserving_piecewise`.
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

end MeasureTheory
