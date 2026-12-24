/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Quantile.Median

/-!
# Existence of a median

Tau Ceti shows that the quantile at level `1 / 2` of a probability measure on `ℝ` is a median. Here
this is stated for a real function on a space with a finite measure: there is a number `m` such that
`{f ≤ m}` and `{m ≤ f}` each have at least half of the total mass.

## Main declarations

* `ProbabilityTheory.exists_median`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **Every real function has a median** for a finite measure. For a probability measure and a
random variable `f` this is a number `m` with `ℙ (f ≤ m) ≥ 1 / 2` and `ℙ (m ≤ f) ≥ 1 / 2`. -/
theorem exists_median {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : AEMeasurable f μ) :
    ∃ m : ℝ, μ.real univ / 2 ≤ μ.real {ω | f ω ≤ m} ∧ μ.real univ / 2 ≤ μ.real {ω | m ≤ f ω} := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hf' : AEMeasurable f ((μ univ)⁻¹ • μ) := hf.smul_measure _
  have := (Measure.isProbabilityMeasure_map_iff hf').2 inferInstance
  have hmed := Measure.isMedian_quantile_half (((μ univ)⁻¹ • μ).map f)
  set m := (((μ univ)⁻¹ • μ).map f).quantile 2⁻¹
  obtain ⟨hlo, hhi⟩ := Measure.isMedian_iff.1 hmed
  have hpos : 0 < μ.real univ := measureReal_univ_pos
  rw [map_measureReal_apply_of_aemeasurable hf' measurableSet_Iic, measureReal_ennreal_smul_apply,
    ENNReal.toReal_inv, ← measureReal_def, le_inv_mul_iff₀ hpos] at hlo
  rw [map_measureReal_apply_of_aemeasurable hf' measurableSet_Ici, measureReal_ennreal_smul_apply,
    ENNReal.toReal_inv, ← measureReal_def, le_inv_mul_iff₀ hpos] at hhi
  exact ⟨m, hlo, hhi⟩

end ProbabilityTheory
