/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of products over a product measure indexed by `Option`

Under the product measure `⊗_{i : Option ι} μ i`, the coordinate `none` is independent of the
others, so the integral of `h (x ∘ some) * g (x none)` is the product of the integrals.

## Main declarations

* `MeasureTheory.integral_pi_option_mul`
* `MeasureTheory.integral_pi_option_comp_some`: the coordinate `none` integrates out
* `MeasureTheory.Integrable.pi_option_comp_some`: an integrable function of the coordinates `some i`
  is integrable for the larger product
* `MeasureTheory.Integrable.pi_option_mul`: the product with an integrable function of the
  coordinate `none` is integrable
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **The extra coordinate of an `Option`-indexed product measure is independent of the others.**
For σ-finite measures `μ i`,
`∫ h (x ∘ some) g (x none) d(⊗_i μ i) = ∫ h d(⊗_i μ (some i)) ∫ g dμ none`
(no integrability needed). -/
theorem integral_pi_option_mul {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Option ι → Measure α) [∀ i, SigmaFinite (μ i)] (h : (ι → α) → ℝ) (g : α → ℝ) :
    ∫ x, h (fun i => x (some i)) * g (x none) ∂Measure.pi μ =
      (∫ y, h y ∂Measure.pi fun i => μ (some i)) * ∫ a, g a ∂μ none := by
  rw [← Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => α) μ, integral_map_equiv]
  exact integral_prod_mul (μ := Measure.pi fun i => μ (some i)) (ν := μ none) h g

/-- A function of the coordinates `some i` has the same integral for the product over `Option ι`
as for the product over `ι`, if the law of the coordinate `none` is a probability measure (no
measurability of the function is needed). -/
theorem integral_pi_option_comp_some {ι α E : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Option ι → Measure α) [∀ i, SigmaFinite (μ i)]
    [IsProbabilityMeasure (μ none)] (h : (ι → α) → E) :
    ∫ x, h (fun i => x (some i)) ∂Measure.pi μ = ∫ y, h y ∂Measure.pi fun i => μ (some i) := by
  rw [← Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => α) μ, integral_map_equiv]
  exact (integral_fun_fst (μ := Measure.pi fun i => μ (some i)) (ν := μ none) h).trans (by simp)

/-- An integrable function of finitely many coordinates stays integrable when one coordinate `none`
with a finite law is added. -/
theorem Integrable.pi_option_comp_some {ι α E : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Option ι → Measure α} [∀ i, SigmaFinite (μ i)]
    [IsFiniteMeasure (μ none)] {f : (ι → α) → E}
    (hf : Integrable f (Measure.pi fun i => μ (some i))) :
    Integrable (fun x : Option ι → α => f fun i => x (some i)) (Measure.pi μ) := by
  rw [← Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => α) μ, integrable_map_equiv]
  exact hf.comp_fst (μ none)

/-- The product of an integrable function of finitely many coordinates and an integrable function of
one further coordinate `none` is integrable. -/
theorem Integrable.pi_option_mul {ι α 𝕜 : Type*} [Fintype ι] [MeasurableSpace α] [NormedRing 𝕜]
    {μ : Option ι → Measure α} [∀ i, SigmaFinite (μ i)] {f : (ι → α) → 𝕜} {g : α → 𝕜}
    (hf : Integrable f (Measure.pi fun i => μ (some i))) (hg : Integrable g (μ none)) :
    Integrable (fun x : Option ι → α => f (fun i => x (some i)) * g (x none)) (Measure.pi μ) := by
  rw [← Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => α) μ, integrable_map_equiv]
  exact hf.mul_prod hg

end MeasureTheory
