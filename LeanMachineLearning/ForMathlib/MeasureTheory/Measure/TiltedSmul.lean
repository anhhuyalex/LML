/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The density of a tilted measure, and tilted averages along an equivalence

`MeasureTheory.Measure.tilted_eq_withDensity_ofReal`: the density that defines a tilted measure.

`MeasureTheory.MeasurePreserving.integral_tilted_comp`: a measure-preserving measurable equivalence
transports both the exponent and the observable of a tilted average.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- The defining formula of `Measure.tilted`, for rewriting: the density is
`ENNReal.ofReal (exp (f x) / ∫ exp f)`. -/
theorem Measure.tilted_eq_withDensity_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) :
    μ.tilted f = μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x) / ∫ x, Real.exp (f x) ∂μ) :=
  rfl

/-- **Integrals against a tilted measure along a measure-preserving equivalence**: the equivalence
transports both the exponent and the observable. -/
theorem MeasurePreserving.integral_tilted_comp {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (F : β → ℝ)
    (Φ : β → E) : ∫ x, Φ (e x) ∂μ.tilted (fun x => F (e x)) = ∫ y, Φ y ∂ν.tilted F := by
  rw [integral_tilted, integral_tilted]
  have hZ : ∫ x, Real.exp (F (e x)) ∂μ = ∫ y, Real.exp (F y) ∂ν :=
    he.integral_comp' (fun y => Real.exp (F y))
  rw [hZ]
  exact he.integral_comp' (fun y => (Real.exp (F y) / ∫ y, Real.exp (F y) ∂ν) • Φ y)

end MeasureTheory
