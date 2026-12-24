/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate

/-!
# Conditioning a product measure on one coordinate

Under a product measure, the probability of an event is the average over the value `x` of the
coordinate `j` of the probability that the event holds after the coordinate `j` is set to `x`. This
is the form of conditioning in which the other coordinates keep their independence.

## Main results

* `MeasureTheory.measureReal_pi_eq_integral_update`: the formula.
* `MeasureTheory.measureReal_pi_le_of_ae_update_le`: a bound for almost every value `x` is a bound
  for the event.
-/

public section

open Function

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) {S : Set (∀ i, X i)}

/-- The probability of an event under a product measure is the average, over the value `x` of one
coordinate, of the probability of the event with this coordinate set to `x`. -/
theorem measureReal_pi_eq_integral_update (hS : MeasurableSet S) :
    (Measure.pi μ).real S = ∫ x, (Measure.pi μ).real {ξ | update ξ j x ∈ S} ∂μ j := by
  have hm : Measurable fun p : (∀ i, X i) × X j => update p.1 j p.2 := measurable_update'
  rw [measureReal_def, ← (measurePreserving_update_pi μ j).measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hm hS)]
  exact (integral_toReal (measurable_measure_prodMk_right (hm hS)).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

/-- If an event has probability at most `c` after the coordinate `j` is set to `x`, for almost
every `x`, then it has probability at most `c`. -/
theorem measureReal_pi_le_of_ae_update_le (hS : MeasurableSet S) {c : ℝ}
    (h : ∀ᵐ x ∂μ j, (Measure.pi μ).real {ξ | update ξ j x ∈ S} ≤ c) :
    (Measure.pi μ).real S ≤ c := by
  rw [measureReal_pi_eq_integral_update μ j hS]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (integrable_const c)
    h).trans_eq (by simp)

end MeasureTheory
