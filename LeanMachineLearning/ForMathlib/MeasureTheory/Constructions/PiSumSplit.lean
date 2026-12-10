/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Splitting a finite product measure along a sum decomposition of the index set

If the index set is relabelled as a disjoint union, `φ : κ₁ ⊕ κ₂ ≃ ι`, a product measure over `ι`
splits into the product of the two block product measures. This is the form of the cavity
decomposition used when the first block is indexed by `Fin m` and the second by a small `Fin n`.

## Main declarations

* `MeasureTheory.exists_measurePreserving_pi_sum_split`: the split is a measure-preserving
  measurable equivalence, `x ↦ (x ∘ φ ∘ inl, x ∘ φ ∘ inr)`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Splitting a product measure along `φ : κ₁ ⊕ κ₂ ≃ ι`.** There is a measurable equivalence
`x ↦ (x ∘ φ ∘ inl, x ∘ φ ∘ inr)` carrying the product measure over `ι` to the product of the two
block product measures. -/
theorem exists_measurePreserving_pi_sum_split {X ι κ₁ κ₂ : Type*} [MeasurableSpace X] [Fintype ι]
    [Fintype κ₁] [Fintype κ₂] (φ : κ₁ ⊕ κ₂ ≃ ι) (μ : Measure X) [SigmaFinite μ] :
    ∃ T : (ι → X) ≃ᵐ (κ₁ → X) × (κ₂ → X),
      MeasurePreserving T (Measure.pi fun _ : ι => μ)
        ((Measure.pi fun _ : κ₁ => μ).prod (Measure.pi fun _ : κ₂ => μ)) ∧
      ∀ x, T x = (fun i => x (φ (Sum.inl i)), fun j => x (φ (Sum.inr j))) := by
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ : ι => X) φ).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : κ₁ ⊕ κ₂ => X), ?_, fun x => ?_⟩
  · exact (measurePreserving_piCongrLeft (α := fun _ : ι => X) (fun _ => μ) φ).symm.trans
      (measurePreserving_sumPiEquivProdPi (X := fun _ : κ₁ ⊕ κ₂ => X) (fun _ => μ))
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    · simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

end MeasureTheory
