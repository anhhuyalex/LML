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

end MeasureTheory
