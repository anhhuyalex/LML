/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Exponential tilting does not see the scale of the base measure

`(c • μ).tilted f = μ.tilted f` for a finite nonzero constant `c`: the normalizer absorbs the
scale. This lets a finite base measure (such as a counting measure on a finite spin space) be
replaced by a probability measure without changing the Gibbs measure.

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

/-- Tilting is invariant under rescaling the base measure by a finite nonzero constant. -/
theorem tilted_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) {c : ENNReal}
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) : (c • μ).tilted f = μ.tilted f := by
  rw [Measure.tilted_eq_withDensity_ofReal, Measure.tilted_eq_withDensity_ofReal,
    withDensity_smul_measure, integral_smul_measure, ← withDensity_smul' c _ hc]
  congr 1
  funext x
  have hct : (c.toReal : ℝ) ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩
  rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  rw [← mul_div_assoc, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_div_mul_left _ _ hct]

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
