/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Finite combinations of measures with real coefficients

A measure `μ = ∑ i ∈ s, ENNReal.ofReal (c i) • ν i` with real coefficients `c i ≥ 0` gives the real
mass `∑ i ∈ s, c i * (ν i).real S` to a set `S`.

## Main results

* `MeasureTheory.measureReal_eq_sum_of_eq_sum_smul`: the real mass of a set.
* `MeasureTheory.measureReal_smul_add_smul`: the same for two measures and coefficients in `[0, ∞)`.
* `MeasureTheory.sum_eq_one_of_eq_sum_smul`: the coefficients have the sum `1`, if all measures are
  probability measures.
-/

@[expose] public section

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι} {c : ι → ℝ} {μ : Measure Ω}
  {ν : ι → Measure Ω}

/-- The real mass of a set for a combination of measures with nonnegative real coefficients. -/
theorem measureReal_eq_sum_of_eq_sum_smul (hc : ∀ i ∈ s, 0 ≤ c i)
    (hμ : μ = ∑ i ∈ s, ENNReal.ofReal (c i) • ν i) {S : Set Ω}
    (hS : ∀ i ∈ s, ν i S ≠ ⊤ := by finiteness) : μ.real S = ∑ i ∈ s, c i * (ν i).real S := by
  rw [hμ, measureReal_def, sum_apply, ENNReal.toReal_sum fun i hi => by
    simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hS i hi)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← measureReal_def, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (hc i hi)]

/-- If a probability measure is a combination of probability measures with nonnegative real
coefficients, then the coefficients have the sum `1`. -/
theorem sum_eq_one_of_eq_sum_smul [IsProbabilityMeasure μ]
    (hν : ∀ i ∈ s, IsProbabilityMeasure (ν i)) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hμ : μ = ∑ i ∈ s, ENNReal.ofReal (c i) • ν i) : ∑ i ∈ s, c i = 1 := by
  have h := measureReal_eq_sum_of_eq_sum_smul hc hμ (S := Set.univ) fun i hi => by
    have := hν i hi
    finiteness
  rw [probReal_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := hν i hi
  rw [probReal_univ, mul_one]

/-- The real mass of a set for a combination of two finite measures. -/
theorem measureReal_smul_add_smul {ν ν' : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (S : Set Ω) :
    (a • ν + b • ν').real S = a.toReal * ν.real S + b.toReal * ν'.real S := by
  rw [measureReal_add_apply (by simp [ENNReal.mul_eq_top, ha]) (by simp [ENNReal.mul_eq_top, hb]),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]

end MeasureTheory
