/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Transferring iterated centred moments along a family of maps

Let `G ω` and `G' ω` be measures depending on an outer variable `ω`, and `f ω : X → Y` maps such
that every integral against `G' ω` equals the integral of the composition against `G ω`; this holds
when `G' ω` is the image of `G ω` under `f ω`. Then the iterated mean and every iterated centred
moment `E ⟨(φ − E ⟨φ⟩)ⁿ⟩` agree for the two families.

* `MeasureTheory.integral_integral_sub_pow_eq_of_forall_integral_eq`: the centred moments agree.

In Talagrand's Section 4.6 this transfers moment bounds from the Gaussian-convolved Gibbs measure
of the magnetization to the spin configurations.
-/

@[expose] public section

namespace MeasureTheory

/-- **Iterated centred moments transfer along integral identities.** If
`∫ g dG' ω = ∫ g ∘ f ω dG ω` for every measurable `g` and every `ω`, then for measurable `φ`,
`E ∫ (φ ∘ f ω − E ∫ φ ∘ f)ⁿ dG ω = E ∫ (φ − E ∫ φ dG')ⁿ dG' ω`. -/
theorem integral_integral_sub_pow_eq_of_forall_integral_eq {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {G : Ω → Measure X}
    {G' : Ω → Measure Y} (f : Ω → X → Y)
    (ht : ∀ ω (g : Y → ℝ), Measurable g → ∫ y, g y ∂G' ω = ∫ x, g (f ω x) ∂G ω)
    {φ : Y → ℝ} (hφ : Measurable φ) (n : ℕ) :
    ∫ ω, ∫ x, (φ (f ω x) - ∫ ω', ∫ x', φ (f ω' x') ∂G ω' ∂P) ^ n ∂G ω ∂P =
      ∫ ω, ∫ y, (φ y - ∫ ω', ∫ y', φ y' ∂G' ω' ∂P) ^ n ∂G' ω ∂P := by
  have hc : ∫ ω', ∫ x', φ (f ω' x') ∂G ω' ∂P = ∫ ω', ∫ y', φ y' ∂G' ω' ∂P :=
    integral_congr_ae (ae_of_all _ fun ω' => (ht ω' φ hφ).symm)
  rw [hc]
  exact integral_congr_ae (ae_of_all _ fun ω => (ht ω _ ((hφ.sub_const _).pow_const n)).symm)

end MeasureTheory
