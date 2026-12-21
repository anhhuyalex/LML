/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Zipping two infinite product measures

The product of two infinite product measures `(⊗ᵢ μᵢ) ⊗ (⊗ᵢ νᵢ)` is carried by the coordinatewise
pairing `(x, y) ↦ (xᵢ, yᵢ)ᵢ` to the infinite product `⊗ᵢ (μᵢ ⊗ νᵢ)`. Mathlib has the finite
version (`measurePreserving_arrowProdEquivProdArrow`) and the cylinder criterion
`Measure.eq_infinitePi`, which we combine. Conversely, splitting the coordinates of `⊗ᵢ (μᵢ ⊗ νᵢ)`
gives `(⊗ᵢ μᵢ) ⊗ (⊗ᵢ νᵢ)` (`MeasureTheory.Measure.infinitePi_prod_map_unzip`). Similarly the
replicas `r ∈ R` of independent vectors `x_i : R → X` with i.i.d. coordinates are independent
copies of `⊗ᵢ μᵢ` (`MeasureTheory.Measure.infinitePi_pi_map_transpose`).

A sequence of independent variables can also be cut into finite blocks, with one more independent
variable for every block (`MeasureTheory.Measure.infinitePi_prod_map_blocks`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pairing the coordinates of a pair of infinite product measures gives the infinite product of
the product measures. -/
theorem infinitePi_prod_map_zip (μ : ι → Measure X) (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((infinitePi μ).prod (infinitePi ν)).map (fun p i => (p.1 i, p.2 i)) =
      infinitePi fun i => (μ i).prod (ν i) := by
  have hz : Measurable fun p : (ι → X) × (ι → Y) => fun i => (p.1 i, p.2 i) := by fun_prop
  refine eq_infinitePi (fun i => (μ i).prod (ν i)) fun s t ht => ?_
  rw [Measure.map_apply hz (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  have hpre : (fun p : (ι → X) × (ι → Y) => fun i => (p.1 i, p.2 i)) ⁻¹' Set.pi (↑s) t =
      Prod.map s.restrict s.restrict ⁻¹'
        ((MeasurableEquiv.arrowProdEquivProdArrow X Y s).symm ⁻¹'
          Set.univ.pi fun i : s => t i) := by
    ext p
    simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  have hmap : ((infinitePi μ).prod (infinitePi ν)).map (Prod.map s.restrict s.restrict) =
      (Measure.pi fun i : s => μ i).prod (Measure.pi fun i : s => ν i) := by
    rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
      infinitePi_map_restrict, infinitePi_map_restrict]
  have hbox : MeasurableSet (Set.univ.pi fun i : s => t i) :=
    MeasurableSet.univ_pi fun i => ht i i.property
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict s |>.prodMap
    (Finset.measurable_restrict s)) ((MeasurableEquiv.measurable _) hbox), hmap,
    ((measurePreserving_arrowProdEquivProdArrow X Y s (fun i => μ i) (fun i => ν i)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow X Y s)).measure_preimage hbox.nullMeasurableSet,
    Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i => ((μ i).prod (ν i)) (t i)

/-- **Unzipping.** Splitting the coordinates of an infinite product of product measures gives the
product of the two infinite products: the first and the second components are independent. -/
theorem infinitePi_prod_map_unzip (μ : ι → Measure X) (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (infinitePi fun i => (μ i).prod (ν i)).map (fun g => (fun i => (g i).1, fun i => (g i).2)) =
      (infinitePi μ).prod (infinitePi ν) := by
  rw [← infinitePi_prod_map_zip, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- **Transposing replicas.** Let `x_i : R → X`, `i ∈ ι`, be independent, each with `|R|` i.i.d.
coordinates of law `μ i`. Then the `|R|` families `(x_i r)_i`, `r ∈ R`, are independent copies of
the product `⊗ᵢ μ i`. -/
theorem infinitePi_pi_map_transpose {R : Type*} [Fintype R] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (infinitePi fun i => Measure.pi fun _ : R => μ i).map (fun x r i => x i r) =
      Measure.pi fun _ : R => infinitePi μ := by
  have h1 := infinitePi_map_curry (ι := ι) (κ := R) fun i _ => μ i
  have h2 := infinitePi_map_curry (ι := R) (κ := ι) fun _ i => μ i
  have h3 := infinitePi_map_piCongrLeft (X := fun _ : R × ι => X) (fun p : R × ι => μ p.2)
    (Equiv.prodComm ι R)
  simp only [infinitePi_eq_pi] at h1 h2
  rw [← h1, ← h2, ← h3, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- An infinite family of independent pairs `(x_i 0, x_i 1)` with i.i.d. components gives two
independent infinite product families `(x_i 0)_i` and `(x_i 1)_i`: the case `R = Fin 2` of
`infinitePi_pi_map_transpose`. -/
theorem infinitePi_pi_two_map_unzip (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    (infinitePi fun i => Measure.pi fun _ : Fin 2 => μ i).map
        (fun x => (fun i => x i 0, fun i => x i 1)) =
      (infinitePi μ).prod (infinitePi μ) := by
  rw [← (measurePreserving_finTwoArrow (infinitePi μ)).map_eq, ← infinitePi_pi_map_transpose,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Blocks of a sequence of independent variables.** Let `e` be an injective map of `ι × R` to
`κ`. The blocks `(x (e (i, r)))_r` of an independent family `x` with the law `μ`, each with one
more independent variable of law `ν`, are independent with the law `μ^R ⊗ ν`. -/
theorem infinitePi_prod_map_blocks {κ R : Type*} [Fintype R] (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {e : ι × R → κ} (he : Function.Injective e) :
    ((infinitePi fun _ : κ => μ).prod (infinitePi fun _ : ι => ν)).map
        (fun p i => (fun r => p.1 (e (i, r)), p.2 i)) =
      infinitePi fun _ : ι => (Measure.pi fun _ : R => μ).prod ν := by
  have h1 : (infinitePi fun _ : κ => μ).map (fun x i r => x (e (i, r))) =
      infinitePi fun _ : ι => Measure.pi fun _ : R => μ := by
    have h := Measure.infinitePi_map_curry (ι := ι) (κ := R) fun _ _ => μ
    rw [← map_infinitePi_infinitePi_of_inj (P := fun _ : κ => μ) he,
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  rw [← Measure.infinitePi_prod_map_zip, ← h1]
  have h2 := Measure.map_prod_map (infinitePi fun _ : κ => μ) (infinitePi fun _ : ι => ν)
    (f := fun x i r => x (e (i, r))) (g := id) (by fun_prop) measurable_id
  rw [Measure.map_id] at h2
  rw [h2, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Associating an outer factor with the coordinatewise pairing of two infinite products. -/
theorem prod_infinitePi_map_assoc_zip {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (ν₁ : ι → Measure X) (ν₂ : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (ν₁ i)] [∀ i, IsProbabilityMeasure (ν₂ i)] :
    ((μ.prod (infinitePi ν₁)).prod (infinitePi ν₂)).map
        (fun p => (p.1.1, fun i => (p.1.2 i, p.2 i))) =
      μ.prod (infinitePi fun i => (ν₁ i).prod (ν₂ i)) := by
  have hz : Measurable fun p : (ι → X) × (ι → Y) => fun i => (p.1 i, p.2 i) := by fun_prop
  have hassoc := measurePreserving_prodAssoc μ (infinitePi ν₁) (infinitePi ν₂)
  have hmap := Measure.map_prod_map μ ((infinitePi ν₁).prod (infinitePi ν₂))
    (f := id) (g := fun p : (ι → X) × (ι → Y) => fun i => (p.1 i, p.2 i)) measurable_id hz
  rw [infinitePi_prod_map_zip ν₁ ν₂, Measure.map_id] at hmap
  rw [hmap, ← hassoc.map_eq, Measure.map_map (measurable_id.prodMap hz)
    MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- Let `(a_k, (x_{k,i})_i)`, `k ∈ κ`, be independent pairs, each with a product law, and let
`(y_{k,i})` be an independent array that is independent of them. Attaching `y_{k,i}` to `x_{k,i}`
gives independent pairs `(a_k, ((x_{k,i}, y_{k,i}))_i)`, again with product laws. -/
theorem prod_infinitePi_map_attach_marks {κ A : Type*} [MeasurableSpace A]
    (π : κ → Measure A) [∀ k, IsProbabilityMeasure (π k)]
    (ν : κ → ι → Measure X) [∀ k i, IsProbabilityMeasure (ν k i)]
    (γ : κ → ι → Measure Y) [∀ k i, IsProbabilityMeasure (γ k i)] :
    ((infinitePi fun k => (π k).prod (infinitePi (ν k))).prod
        (infinitePi fun k => infinitePi (γ k))).map
      (fun p k => ((p.1 k).1, fun i => ((p.1 k).2 i, p.2 k i))) =
      infinitePi fun k => (π k).prod (infinitePi fun i => (ν k i).prod (γ k i)) := by
  have hpi := infinitePi_map_pi
    (fun k => ((π k).prod (infinitePi (ν k))).prod (infinitePi (γ k)))
    (f := fun _ w => ((w.1.1, fun i => (w.1.2 i, w.2 i)) : A × (ι → X × Y)))
    (fun _ => by fun_prop)
  simp only [prod_infinitePi_map_assoc_zip] at hpi
  rw [← hpi, ← infinitePi_prod_map_zip (fun k => (π k).prod (infinitePi (ν k)))
    (fun k => infinitePi (γ k)), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end MeasureTheory.Measure
