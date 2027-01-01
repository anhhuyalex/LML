/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Splitting a finite product measure along a sum decomposition of the index set

If the index set is relabelled as a disjoint union, `φ : κ₁ ⊕ κ₂ ≃ ι`, a product measure over `ι`
splits into the product of the two block product measures, also for coordinates with different
spaces and laws. This is the form of the cavity
decomposition used when the first block is indexed by `Fin m` and the second by a small `Fin n`.

## Main declarations

* `MeasureTheory.measurePreserving_pi_sum_split`: the split `x ↦ (x ∘ φ ∘ inl, x ∘ φ ∘ inr)` is
  measure preserving.
* `MeasureTheory.measurePreserving_pi_sum_split_prod`: the same split next to a second factor,
  `(x, t) ↦ ((x ∘ φ ∘ inl, t), x ∘ φ ∘ inr)`.
* `MeasureTheory.measurePreserving_pi_sum_split_prodAssoc`: the split
  `(x, t) ↦ (x ∘ φ ∘ inl, (x ∘ φ ∘ inr, t))`.
* `MeasureTheory.measurePreserving_pi_sum_inl`, `MeasureTheory.measurePreserving_pi_sum_inr`: the
  restriction of a product measure over `κ₁ ⊕ κ₂` to one block is the product measure over it.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Splitting a product measure along `φ : κ₁ ⊕ κ₂ ≃ ι`.** The map
`x ↦ (x ∘ φ ∘ inl, x ∘ φ ∘ inr)` carries the product measure over `ι` to the product of the two
block product measures. The coordinates may have different spaces `X i` and laws `μ i`. -/
theorem measurePreserving_pi_sum_split {ι κ₁ κ₂ : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [Fintype ι] [Fintype κ₁] [Fintype κ₂] (φ : κ₁ ⊕ κ₂ ≃ ι)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving
      (fun x : ∀ i, X i =>
        ((fun i => x (φ (Sum.inl i)), fun j => x (φ (Sum.inr j))) :
          (∀ i, X (φ (Sum.inl i))) × (∀ j, X (φ (Sum.inr j)))))
      (Measure.pi μ)
      ((Measure.pi fun i => μ (φ (Sum.inl i))).prod
        (Measure.pi fun j => μ (φ (Sum.inr j)))) := by
  have h := (measurePreserving_piCongrLeft μ φ).symm.trans
    (measurePreserving_sumPiEquivProdPi (X := fun s => X (φ s)) (fun s => μ (φ s)))
  convert h using 1
  funext x
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  · simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- **Splitting off a block of coordinates next to a second factor.** For `φ : κ₁ ⊕ κ₂ ≃ ι`, the
map `(x, t) ↦ ((x ∘ φ ∘ inl, t), x ∘ φ ∘ inr)` carries `μ^ι ⊗ τ` to `(μ^κ₁ ⊗ τ) ⊗ μ^κ₂`. -/
theorem measurePreserving_pi_sum_split_prod {X T ι κ₁ κ₂ : Type*} [MeasurableSpace X]
    [MeasurableSpace T] [Fintype ι] [Fintype κ₁] [Fintype κ₂] (φ : κ₁ ⊕ κ₂ ≃ ι) (μ : Measure X)
    [SigmaFinite μ] (τ : Measure T) [SigmaFinite τ] :
    MeasurePreserving
      (fun b : (ι → X) × T => (((fun i => b.1 (φ (Sum.inl i)), b.2),
        fun j => b.1 (φ (Sum.inr j))) : ((κ₁ → X) × T) × (κ₂ → X)))
      ((Measure.pi fun _ : ι => μ).prod τ)
      (((Measure.pi fun _ : κ₁ => μ).prod τ).prod (Measure.pi fun _ : κ₂ => μ)) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp
    (((MeasurePreserving.id (Measure.pi fun _ : κ₁ => μ)).prod Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc _ _ _).comp
        ((measurePreserving_pi_sum_split φ fun _ => μ).prod (MeasurePreserving.id τ))))

/-- **Splitting a block of coordinates off, with the rest next to a second factor.** For
`φ : κ₁ ⊕ κ₂ ≃ ι`, the map `(x, t) ↦ (x ∘ φ ∘ inl, (x ∘ φ ∘ inr, t))` carries `μ^ι ⊗ τ` to
`μ^κ₁ ⊗ (μ^κ₂ ⊗ τ)`. -/
theorem measurePreserving_pi_sum_split_prodAssoc {X T ι κ₁ κ₂ : Type*} [MeasurableSpace X]
    [MeasurableSpace T] [Fintype ι] [Fintype κ₁] [Fintype κ₂] (φ : κ₁ ⊕ κ₂ ≃ ι) (μ : Measure X)
    [SigmaFinite μ] (τ : Measure T) [SigmaFinite τ] :
    MeasurePreserving
      (fun b : (ι → X) × T => ((fun i => b.1 (φ (Sum.inl i)), fun j => b.1 (φ (Sum.inr j)), b.2) :
        (κ₁ → X) × (κ₂ → X) × T))
      ((Measure.pi fun _ : ι => μ).prod τ)
      ((Measure.pi fun _ : κ₁ => μ).prod ((Measure.pi fun _ : κ₂ => μ).prod τ)) :=
  (measurePreserving_prodAssoc _ _ _).comp
    ((measurePreserving_pi_sum_split φ fun _ => μ).prod (MeasurePreserving.id τ))

/-- **Restriction to the left block.** The marginal of a product probability measure over
`κ₁ ⊕ κ₂` on the coordinates `inl` is the product measure over `κ₁`. -/
theorem measurePreserving_pi_sum_inl {X κ₁ κ₂ : Type*} [MeasurableSpace X] [Fintype κ₁]
    [Fintype κ₂] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : κ₁ ⊕ κ₂ → X => fun i => z (Sum.inl i))
      (Measure.pi fun _ : κ₁ ⊕ κ₂ => μ) (Measure.pi fun _ : κ₁ => μ) :=
  measurePreserving_fst.comp (measurePreserving_pi_sum_split (Equiv.refl _) fun _ => μ)

/-- **Restriction to the right block.** The marginal of a product probability measure over
`κ₁ ⊕ κ₂` on the coordinates `inr` is the product measure over `κ₂`. -/
theorem measurePreserving_pi_sum_inr {X κ₁ κ₂ : Type*} [MeasurableSpace X] [Fintype κ₁]
    [Fintype κ₂] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : κ₁ ⊕ κ₂ → X => fun j => z (Sum.inr j))
      (Measure.pi fun _ : κ₁ ⊕ κ₂ => μ) (Measure.pi fun _ : κ₂ => μ) :=
  measurePreserving_snd.comp (measurePreserving_pi_sum_split (Equiv.refl _) fun _ => μ)

end MeasureTheory
