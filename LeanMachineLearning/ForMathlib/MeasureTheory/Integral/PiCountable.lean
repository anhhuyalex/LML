/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integrals against a finite product of measures on countable spaces

On a finite product of countable spaces the product measure has the point masses
`∏ i, μ i {x i}`, so an integral against it is a series with these weights.

## Main statements

* `MeasureTheory.Measure.real_pi_singleton`: the mass of a point, as a real number.
* `MeasureTheory.integrable_pi_iff_summable`: integrability is summability against the weights.
* `MeasureTheory.integral_pi_eq_tsum`: the integral is the series against the weights.
-/

@[expose] public section

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The mass of a point under a product measure is the product of the masses of its coordinates. -/
theorem Measure.real_pi_singleton (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (x : ∀ i, X i) : (Measure.pi μ).real {x} = ∏ i, (μ i).real {x i} := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

variable [∀ i, MeasurableSingletonClass (X i)] [∀ i, Countable (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
  {E : Type*} [NormedAddCommGroup E]

/-- Integrability against a finite product of finite measures on countable spaces is summability
against the product weights. -/
theorem integrable_pi_iff_summable (F : (∀ i, X i) → E) :
    Integrable F (Measure.pi μ) ↔ Summable fun x => (∏ i, (μ i).real {x i}) * ‖F x‖ := by
  rw [← Measure.sum_smul_dirac (Measure.pi μ), integrable_sum_dirac_iff fun x => measure_ne_top _ _]
  exact summable_congr fun x => by rw [← Measure.real_pi_singleton, measureReal_def]

/-- The integral against a finite product of finite measures on countable spaces is the series
against the product weights. -/
theorem integral_pi_eq_tsum [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : (∀ i, X i) → E) :
    ∫ x, F x ∂Measure.pi μ = ∑' x, (∏ i, (μ i).real {x i}) • F x := by
  rw [← Measure.sum_smul_dirac (Measure.pi μ), integral_sum_dirac fun x => measure_ne_top _ _]
  exact tsum_congr fun x => by rw [← Measure.real_pi_singleton, measureReal_def]

end MeasureTheory
