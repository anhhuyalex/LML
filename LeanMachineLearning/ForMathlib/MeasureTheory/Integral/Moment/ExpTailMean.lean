/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The mean of a variable with an exponential tail

If `μ {f > a + b z} ≤ S exp (-z)` for all `z ≥ 0`, then the mean of the positive part of `f` is at
most `a + b S`. The function `f` need not be measurable.

## Main results

* `MeasureTheory.lintegral_ofReal_le_of_measure_lt_le_exp`.
* `MeasureTheory.integral_le_of_measure_lt_le_exp`: the form with the Bochner integral.
-/

public section

open Real Set

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : Ω → ℝ} {a b S : ℝ}

/-- **The mean from an exponential tail**, for the lower integral of the positive part. No
measurability is needed. -/
theorem lintegral_ofReal_le_of_measure_lt_le_exp [IsProbabilityMeasure μ] (ha : 0 ≤ a)
    (hb : 0 < b) (hS : 0 ≤ S)
    (h : ∀ z, 0 ≤ z → μ {ω | a + b * z < f ω} ≤ ENNReal.ofReal (S * exp (-z))) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (a + b * S) := by
  obtain ⟨g, hgm, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ fun ω ↦ ENNReal.ofReal (f ω)
  have hgt (ω) : g ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgf ω)
  have hm : Measurable fun ω ↦ max ((g ω).toReal - a) 0 :=
    (hgm.ennreal_toReal.sub_const a).max measurable_const
  have htail (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      μ {ω | t < max ((g ω).toReal - a) 0} ≤ ENNReal.ofReal (S * exp (-b⁻¹ * t)) := by
    have ht0 : 0 < t := ht
    rw [neg_mul]
    refine (measure_mono fun ω hω ↦ ?_).trans (h (b⁻¹ * t) (by positivity))
    have h1 : t < (g ω).toReal - a := by
      simpa [ht0.not_gt] using hω
    have h2 : (g ω).toReal ≤ max (f ω) 0 := by
      rw [← ENNReal.toReal_ofReal']
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgf ω)
    have h3 : a + b * (b⁻¹ * t) = a + t := by rw [mul_inv_cancel_left₀ hb.ne']
    rw [mem_ofPred_eq, h3]
    rcases le_total (f ω) 0 with h4 | h4
    · rw [max_eq_right h4] at h2
      linarith
    · rw [max_eq_left h4] at h2
      linarith
  have hint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (S * exp (-b⁻¹ * t)) =
      ENNReal.ofReal (b * S) := by
    have hb' : -b⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hb)
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hb' 0).const_mul S)
      (.of_forall fun t ↦ by positivity), integral_const_mul, integral_exp_mul_Ioi hb']
    congr 1
    simp [mul_comm]
  calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ ω, g ω ∂μ := hfg
    _ ≤ ∫⁻ ω, (ENNReal.ofReal a + ENNReal.ofReal (max ((g ω).toReal - a) 0)) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_add ha (le_max_right _ _)]
        refine ENNReal.le_ofReal_iff_toReal_le (hgt ω) ?_ |>.2 ?_
        · exact add_nonneg ha (le_max_right _ _)
        · linarith [le_max_left ((g ω).toReal - a) 0]
    _ = ENNReal.ofReal a + ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < max ((g ω).toReal - a) 0} := by
        simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        rw [lintegral_eq_lintegral_meas_lt μ (f := fun ω ↦ max ((g ω).toReal - a) 0)
            (.of_forall fun ω ↦ le_max_right _ _) hm.aemeasurable]
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal (b * S) := by
        rw [← hint]
        gcongr ENNReal.ofReal a + ?_
        exact setLIntegral_mono' measurableSet_Ioi htail
    _ = _ := (ENNReal.ofReal_add ha (by positivity)).symm

/-- **The mean from an exponential tail**, for the Bochner integral of a nonnegative function. No
measurability is needed, because the integral of a nonmeasurable function is zero. -/
theorem integral_le_of_measure_lt_le_exp [IsProbabilityMeasure μ] (ha : 0 ≤ a) (hb : 0 < b)
    (hS : 0 ≤ S) (hf : ∀ ω, 0 ≤ f ω)
    (h : ∀ z, 0 ≤ z → μ {ω | a + b * z < f ω} ≤ ENNReal.ofReal (S * exp (-z))) :
    ∫ ω, f ω ∂μ ≤ a + b * S := by
  have h0 : 0 ≤ a + b * S := by positivity
  by_cases hm : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf) hm]
    exact ENNReal.toReal_le_of_le_ofReal h0
      (lintegral_ofReal_le_of_measure_lt_le_exp ha hb hS h)
  · rwa [integral_non_aestronglyMeasurable hm]

end MeasureTheory
