/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Grouping the coordinates of a finite product measure

Splitting the coordinates of a product measure `Measure.pi κ` according to a map `g : I → L` gives
the product over `ℓ : L` of the product measures of the fibres `g ⁻¹' {ℓ}`: the data of different
groups are independent (Mathlib's `infinitePi_map_piCurry` after re-indexing by
`Equiv.sigmaFiberEquiv`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {I L D : Type*} [Fintype I] [Fintype L] [DecidableEq L] [MeasurableSpace D]

/-- **Grouping the coordinates of a finite product measure.** The coordinates of
`Measure.pi κ` grouped by a map `g : I → L` are independent across the groups: the law of
`x ↦ (ℓ, i) ↦ x i` is the product over `ℓ` of the product measures on the fibres of `g`. -/
theorem map_pi_group (g : I → L) (κ : I → Measure D) [∀ i, IsProbabilityMeasure (κ i)] :
    (Measure.pi κ).map (fun x (ℓ : L) (i : {i // g i = ℓ}) => x i.val) =
      Measure.pi fun ℓ : L => Measure.pi fun i : {i // g i = ℓ} => κ i.val := by
  have h1 := map_infinitePi_infinitePi_of_inj (P := κ) (Equiv.sigmaFiberEquiv g).injective
  have h2 := infinitePi_map_piCurry (X := fun _ _ => D) (ι := L) (κ := fun ℓ => {i // g i = ℓ})
    (fun ℓ i => κ i.val)
  rw [← infinitePi_eq_pi, ← infinitePi_eq_pi]
  have h3 : (fun (x : I → D) (ℓ : L) (i : {i // g i = ℓ}) => x i.val) =
      (MeasurableEquiv.piCurry fun (_ : L) (_ : {i // g i = _}) => D) ∘
        (fun (x : I → D) (p : Σ ℓ : L, {i // g i = ℓ}) => x (Equiv.sigmaFiberEquiv g p)) := rfl
  rw [h3, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
  simp only [infinitePi_eq_pi] at h2 ⊢
  exact h2

/-- **Independent functions of the groups.** Functions `f ℓ` of the coordinates in the group
`g ⁻¹' {ℓ}` of a finite product measure have the product of their individual laws as joint law. -/
theorem map_pi_group_map {B : L → Type*} [∀ ℓ, MeasurableSpace (B ℓ)] (g : I → L)
    (κ : I → Measure D) [∀ i, IsProbabilityMeasure (κ i)]
    (f : ∀ ℓ, ({i // g i = ℓ} → D) → B ℓ) (hf : ∀ ℓ, Measurable (f ℓ)) :
    (Measure.pi κ).map (fun x (ℓ : L) => f ℓ fun i => x i.val) =
      Measure.pi fun ℓ : L => (Measure.pi fun i : {i // g i = ℓ} => κ i.val).map (f ℓ) := by
  have h1 : (fun (x : I → D) (ℓ : L) => f ℓ fun i : {i // g i = ℓ} => x i.val) =
      (fun (y : ∀ ℓ : L, {i // g i = ℓ} → D) (ℓ : L) => f ℓ (y ℓ)) ∘
        (fun (x : I → D) (ℓ : L) (i : {i // g i = ℓ}) => x i.val) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_group g κ,
    Measure.pi_map_pi fun ℓ => (hf ℓ).aemeasurable]

end MeasureTheory.Measure
