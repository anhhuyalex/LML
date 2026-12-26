/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Regrouping the coordinates of infinite product measures

This file collects elementary regroupings of independent families.

* `infinitePi_prod_map_zip`: the coordinatewise pairing `(x, y) ↦ (xᵢ, yᵢ)ᵢ` maps
  `(⊗ᵢ μᵢ) ⊗ (⊗ᵢ νᵢ)` to `⊗ᵢ (μᵢ ⊗ νᵢ)`. Mathlib's `Measure.infinitePi_prod_infinitePi` is the case
  in which `μᵢ` and `νᵢ` are measures on the same space.
* `infinitePi_prod_map_unzip`: splitting the coordinates of `⊗ᵢ (μᵢ ⊗ νᵢ)`.
* `measurePreserving_optionRec_prod_infinitePi`: adding one independent coordinate.
* `measurePreserving_infinitePi_infinitePi_comp_of_injective`: selecting the entries of an
  independent array along an injective map.
* `measurePreserving_infinitePi_infinitePi_swap`: transposing an independent array. The case of
  i.i.d. replicas is `infinitePi_pi_map_transpose`.
* `infinitePi_prod_map_blocks`: cutting a sequence of independent variables into finite blocks,
  with one more independent variable for every block.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pairing the coordinates of a pair of infinite product measures gives the infinite product of
the product measures. The spaces can depend on the coordinate, and `μ i` and `ν i` can be measures
on different spaces. -/
theorem infinitePi_prod_map_zip {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((infinitePi μ).prod (infinitePi ν)).map (fun p i => (p.1 i, p.2 i)) =
      infinitePi fun i => (μ i).prod (ν i) := by
  -- it is enough to compare the measures of the cylinders over products of measurable sets
  refine eq_infinitePi_generateFrom
    (C := fun i => Set.image2 (· ×ˢ ·) {s : Set (X i) | MeasurableSet s}
      {s : Set (Y i) | MeasurableSet s})
    (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod) fun s t ht => ?_
  choose! u hu v hv ht using ht
  have h1 : (s : Set ι).pi t = (s : Set ι).pi fun i => u i ×ˢ v i :=
    Set.pi_congr rfl fun i hi => (ht i hi).symm
  have h2 : (fun (p : (∀ i, X i) × ∀ i, Y i) i => (p.1 i, p.2 i)) ⁻¹'
      (s : Set ι).pi (fun i => u i ×ˢ v i) = (s : Set ι).pi u ×ˢ (s : Set ι).pi v := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, ← forall_and]
  rw [h1, map_apply (by fun_prop) (.pi s.countable_toSet fun i hi => (hu i hi).prod (hv i hi))]
  simp only [h2, prod_prod, infinitePi_pi _ hu, infinitePi_pi _ hv, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => by rw [← ht i hi, prod_prod]

/-- **Unzipping.** Splitting the coordinates of an infinite product of product measures gives the
product of the two infinite products: the first and the second components are independent. -/
theorem infinitePi_prod_map_unzip {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (infinitePi fun i => (μ i).prod (ν i)).map (fun g => (fun i => (g i).1, fun i => (g i).2)) =
      (infinitePi μ).prod (infinitePi ν) := by
  rw [← infinitePi_prod_map_zip, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- **Adding one independent coordinate.** An element with the law `μ none` and an independent
family with the law `⊗ᵢ μ (some i)` form together a family indexed by `Option ι` with the law
`⊗ μ`. This is the infinite version of `Measure.pi_map_piOptionEquivProd`. -/
theorem measurePreserving_optionRec_prod_infinitePi {X : Option ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun (p : X none × ∀ i, X (some i)) k => Option.rec p.1 p.2 k)
      ((μ none).prod (infinitePi fun i => μ (some i))) (infinitePi μ) := by
  have hm : Measurable fun (p : X none × ∀ i, X (some i)) (k : Option ι) =>
      (Option.rec p.1 p.2 k : X k) := by
    refine measurable_pi_iff.2 fun k => ?_
    cases k <;> dsimp only <;> fun_prop
  refine ⟨hm, eq_infinitePi μ fun s t ht => ?_⟩
  classical
  rw [map_apply hm (.pi s.countable_toSet ht)]
  -- the coordinate `none` is constrained only if it belongs to `s`
  have hpre : (fun (p : X none × ∀ i, X (some i)) (k : Option ι) =>
      (Option.rec p.1 p.2 k : X k)) ⁻¹' (s : Set (Option ι)).pi t =
      (if none ∈ s then t none else Set.univ) ×ˢ (s.eraseNone : Set ι).pi fun i => t (some i) := by
    ext p
    by_cases h : none ∈ s <;> simp [h, Set.mem_pi, Option.forall]
  rw [hpre, prod_prod, infinitePi_pi _ fun i hi => ht _ (Finset.mem_eraseNone.1 hi)]
  by_cases h : none ∈ s
  · rw [ite_eq_left h, ← Finset.mul_prod_erase s _ h, ← Finset.map_some_eraseNone,
      Finset.prod_map]
    rfl
  · rw [ite_eq_right h, measure_univ, one_mul]
    conv_rhs => rw [← Finset.erase_eq_of_notMem h, ← Finset.map_some_eraseNone, Finset.prod_map]
    rfl

/-- **Selecting entries of an independent array.** Let the entries `ω i j` be independent with the
laws `μ i j`. The entries at the places `e s`, for an injective map `e`, are independent with the
laws of these places. This is `map_infinitePi_infinitePi_of_inj` for an iterated product. -/
theorem measurePreserving_infinitePi_infinitePi_comp_of_injective {S : Type*} {κ : ι → Type*}
    {X : ∀ i, κ i → Type*} [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, IsProbabilityMeasure (μ i j)] {e : S → Σ i, κ i} (he : Function.Injective e) :
    MeasurePreserving (fun (ω : ∀ i j, X i j) s => ω (e s).1 (e s).2)
      (infinitePi fun i => infinitePi (μ i)) (infinitePi fun s => μ (e s).1 (e s).2) := by
  have h := map_infinitePi_infinitePi_of_inj (P := fun p : Σ i, κ i => μ p.1 p.2) he
  rw [← infinitePi_map_piCurry_symm, map_map (by fun_prop) (by fun_prop)] at h
  exact ⟨by fun_prop, h⟩

/-- **Transposing an independent array.** If the entries `ω i k` are independent with the laws
`μ i k`, then the columns are independent, and the column `k` has the law `⊗ᵢ μ i k`. For finite
index types and σ-finite measures this is `measurePreserving_pi_pi_swap`. -/
theorem measurePreserving_infinitePi_infinitePi_swap {κ : Type*} {X : ι → κ → Type*}
    [∀ i k, MeasurableSpace (X i k)] (μ : ∀ i k, Measure (X i k))
    [∀ i k, IsProbabilityMeasure (μ i k)] :
    MeasurePreserving (fun (ω : ∀ i k, X i k) k i => ω i k)
      (infinitePi fun i => infinitePi (μ i)) (infinitePi fun k => infinitePi fun i => μ i k) := by
  have h := measurePreserving_infinitePi_infinitePi_comp_of_injective μ
    (e := fun p : Σ _ : κ, ι => ⟨p.2, p.1⟩) (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
  exact MeasurePreserving.comp ⟨by fun_prop, infinitePi_map_piCurry fun k i => μ i k⟩ h

/-- **Transposing replicas.** Let `x_i : R → X`, `i ∈ ι`, be independent, each with `|R|` i.i.d.
coordinates of law `μ i`. Then the `|R|` families `(x_i r)_i`, `r ∈ R`, are independent copies of
the product `⊗ᵢ μ i`. -/
theorem infinitePi_pi_map_transpose {R : Type*} [Fintype R] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (infinitePi fun i => Measure.pi fun _ : R => μ i).map (fun x r i => x i r) =
      Measure.pi fun _ : R => infinitePi μ := by
  simpa only [infinitePi_eq_pi] using
    (measurePreserving_infinitePi_infinitePi_swap fun i (_ : R) => μ i).map_eq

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
