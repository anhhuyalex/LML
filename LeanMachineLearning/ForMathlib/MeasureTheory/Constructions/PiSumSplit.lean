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
map `(x, t) ↦ ((x ∘ φ ∘ inl, t), x ∘ φ ∘ inr)` carries `⊗μ i ⊗ τ` to `(⊗_κ₁ ⊗ τ) ⊗ ⊗_κ₂`. -/
theorem measurePreserving_pi_sum_split_prod {T ι κ₁ κ₂ : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace T] [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (φ : κ₁ ⊕ κ₂ ≃ ι) (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (τ : Measure T)
    [SigmaFinite τ] :
    MeasurePreserving
      (fun b : (∀ i, X i) × T => (((fun i => b.1 (φ (Sum.inl i)), b.2),
        fun j => b.1 (φ (Sum.inr j))) :
          ((∀ i, X (φ (Sum.inl i))) × T) × (∀ j, X (φ (Sum.inr j)))))
      ((Measure.pi μ).prod τ)
      (((Measure.pi fun i => μ (φ (Sum.inl i))).prod τ).prod
        (Measure.pi fun j => μ (φ (Sum.inr j)))) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp
    (((MeasurePreserving.id (Measure.pi fun i => μ (φ (Sum.inl i)))).prod
        Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc _ _ _).comp
        ((measurePreserving_pi_sum_split φ μ).prod (MeasurePreserving.id τ))))

/-- **Splitting a block of coordinates off, with the rest next to a second factor.** For
`φ : κ₁ ⊕ κ₂ ≃ ι`, the map `(x, t) ↦ (x ∘ φ ∘ inl, (x ∘ φ ∘ inr, t))` carries `⊗μ i ⊗ τ` to
`⊗_κ₁ ⊗ (⊗_κ₂ ⊗ τ)`. -/
theorem measurePreserving_pi_sum_split_prodAssoc {T ι κ₁ κ₂ : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace T] [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (φ : κ₁ ⊕ κ₂ ≃ ι) (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (τ : Measure T)
    [SigmaFinite τ] :
    MeasurePreserving
      (fun b : (∀ i, X i) × T =>
        ((fun i => b.1 (φ (Sum.inl i)), fun j => b.1 (φ (Sum.inr j)), b.2) :
          (∀ i, X (φ (Sum.inl i))) × (∀ j, X (φ (Sum.inr j))) × T))
      ((Measure.pi μ).prod τ)
      ((Measure.pi fun i => μ (φ (Sum.inl i))).prod
        ((Measure.pi fun j => μ (φ (Sum.inr j))).prod τ)) :=
  (measurePreserving_prodAssoc _ _ _).comp
    ((measurePreserving_pi_sum_split φ μ).prod (MeasurePreserving.id τ))

/-- **Restriction to the left block.** The marginal of a product probability measure over
`κ₁ ⊕ κ₂` on the coordinates `inl` is the product measure over `κ₁`. -/
theorem measurePreserving_pi_sum_inl {κ₁ κ₂ : Type*} {X : κ₁ ⊕ κ₂ → Type*}
    [∀ i, MeasurableSpace (X i)] [Fintype κ₁] [Fintype κ₂] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun z : ∀ i, X i => fun i => z (Sum.inl i))
      (Measure.pi μ) (Measure.pi fun i => μ (Sum.inl i)) :=
  measurePreserving_fst.comp (measurePreserving_pi_sum_split (Equiv.refl _) μ)

/-- **Restriction to the right block.** The marginal of a product probability measure over
`κ₁ ⊕ κ₂` on the coordinates `inr` is the product measure over `κ₂`. -/
theorem measurePreserving_pi_sum_inr {κ₁ κ₂ : Type*} {X : κ₁ ⊕ κ₂ → Type*}
    [∀ i, MeasurableSpace (X i)] [Fintype κ₁] [Fintype κ₂] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun z : ∀ i, X i => fun j => z (Sum.inr j))
      (Measure.pi μ) (Measure.pi fun j => μ (Sum.inr j)) :=
  measurePreserving_snd.comp (measurePreserving_pi_sum_split (Equiv.refl _) μ)

end MeasureTheory
