/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Exchanging one coordinate of two independent points

Two independent points of a product of probability spaces keep their joint law if they exchange one
coordinate. The factors may be different spaces. For equal factors and a set of coordinates, this is
`TauCeti.measurePreserving_swapCoordsEquiv`.

## Main results

* `MeasureTheory.measurePreserving_exchange_coordinate`: the exchange preserves the measure.
-/

public section

open Function

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]

/-- **Exchanging one coordinate** of two independent points of a product space preserves their joint
law. -/
theorem measurePreserving_exchange_coordinate (i : ι) :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) ↦
        (update z.1 i (z.2 i), update z.2 i (z.1 i)))
      ((Measure.pi P).prod (Measure.pi P)) ((Measure.pi P).prod (Measure.pi P)) := by
  have hU := TauCeti.measurePreserving_update_prod_pi P i
  have hΨ := hU.prod hU
  have hσ : MeasurePreserving (fun w : ((∀ i, X i) × X i) × ((∀ i, X i) × X i) ↦
      ((w.1.1, w.2.2), (w.2.1, w.1.2)))
      (((Measure.pi P).prod (P i)).prod ((Measure.pi P).prod (P i)))
      (((Measure.pi P).prod (P i)).prod ((Measure.pi P).prod (P i))) := by
    refine ⟨by fun_prop, ?_⟩
    refine (Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod isPiSystem_prod
      isPiSystem_prod ((Measure.pi P).toFiniteSpanningSetsIn.prod
        (P i).toFiniteSpanningSetsIn) ((Measure.pi P).toFiniteSpanningSetsIn.prod
        (P i).toFiniteSpanningSetsIn) ?_).symm
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    have hs : MeasurableSet s := hs
    have ht : MeasurableSet t := ht
    have hs' : MeasurableSet s' := hs'
    have ht' : MeasurableSet t' := ht'
    rw [Measure.map_apply (by fun_prop) ((hs.prod ht).prod (hs'.prod ht'))]
    have h : (fun w : ((∀ i, X i) × X i) × ((∀ i, X i) × X i) ↦
        ((w.1.1, w.2.2), (w.2.1, w.1.2))) ⁻¹'
        ((s ×ˢ t) ×ˢ (s' ×ˢ t')) = (s ×ˢ t') ×ˢ (s' ×ˢ t) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod]
      tauto
    simp only [h, Measure.prod_prod]
    ring
  refine ⟨by fun_prop, ?_⟩
  have h1 := (hΨ.comp hσ).map_eq
  have h2 : Prod.map (fun p : (∀ i, X i) × X i ↦ update p.1 i p.2)
        (fun p : (∀ i, X i) × X i ↦ update p.1 i p.2) ∘
      (fun w : ((∀ i, X i) × X i) × ((∀ i, X i) × X i) ↦ ((w.1.1, w.2.2), (w.2.1, w.1.2))) =
      (fun z : (∀ i, X i) × (∀ i, X i) ↦ (update z.1 i (z.2 i), update z.2 i (z.1 i))) ∘
        Prod.map (fun p : (∀ i, X i) × X i ↦ update p.1 i p.2)
          (fun p : (∀ i, X i) × X i ↦ update p.1 i p.2) := by
    funext w
    simp
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), hΨ.map_eq] at h1
  exact h1

end MeasureTheory
