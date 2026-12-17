/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The density of a smaller measure

If `μ₀ ≤ μ`, then `μ₀` has a density with respect to `μ` that is measurable and has values in the
unit interval, everywhere and not only almost everywhere.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- A measure `μ₀ ≤ μ` has a density with respect to `μ` with values in `[0, 1]`. -/
theorem exists_measurable_withDensity_eq_of_le {α : Type*} {mα : MeasurableSpace α}
    {μ μ₀ : Measure α} [SigmaFinite μ] (h : μ₀ ≤ μ) :
    ∃ φ : α → unitInterval, Measurable φ ∧ μ₀ = μ.withDensity fun x => ENNReal.ofReal (φ x) := by
  have := Measure.sigmaFinite_of_le μ h
  refine ⟨fun x => projIcc 0 1 zero_le_one (μ₀.rnDeriv μ x).toReal,
    continuous_projIcc.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ₀ μ (Measure.absolutelyContinuous_of_le h)]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
  have h1 : (μ₀.rnDeriv μ x).toReal ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)⟩
  rw [projIcc_of_mem _ h1, ENNReal.ofReal_toReal (hx.trans_lt ENNReal.one_lt_top).ne]

end MeasureTheory
