/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Averaging a bound that holds for every sample against an interval integral

If a bounded jointly measurable function `F B x` has `∫_{a}^{b} F B x dB ≤ c` for every sample `x`,
then the average over a probability measure of the sample satisfies
`∫_{a}^{b} (∫ F B x dP(x)) dB ≤ c`.  This is the Fubini step that turns the bound
`∫_{B₁}^{B₂} Var_B(S̄) dB ≤ 2 / (β N)`, valid for every fixed field, into a bound for the average
over the random fields (Krzakala--Zdeborová, Exercise 2.2 (3)).

* `intervalIntegrable_integral_of_bounded`: the averaged function is interval integrable.
* `intervalIntegral_integral_le_of_forall_le`: the averaged bound.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {P : Measure X} {F : ℝ → X → ℝ} {M : ℝ}

/-- The average over a probability measure of a bounded jointly measurable function of `(B, x)` is
interval integrable in `B`. -/
theorem intervalIntegrable_integral_of_bounded [IsProbabilityMeasure P]
    (hF : Measurable (uncurry F)) (hM : ∀ B x, |F B x| ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun B => ∫ x, F B x ∂P) volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun ?_ (ae_of_all _ fun B => ?_)
  · exact (hF.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := P) (f := F B) (C := M)
      (ae_of_all _ fun x => by simpa using hM B x)
    simp only [Real.norm_eq_abs, probReal_univ, mul_one] at this ⊢
    exact this.trans (le_abs_self M)

/-- **Averaging a bound that holds for every sample.** If `F` is bounded and jointly measurable and
`∫_{a}^{b} F B x dB ≤ c` for every `x`, then `∫_{a}^{b} ∫ F B x dP dB ≤ c`. -/
theorem intervalIntegral_integral_le_of_forall_le [IsProbabilityMeasure P]
    (hF : Measurable (uncurry F)) (hM : ∀ B x, |F B x| ≤ M) {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ x, ∫ B in a..b, F B x ≤ c) : ∫ B in a..b, ∫ x, F B x ∂P ≤ c := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]; infer_instance
  have h_int : Integrable (uncurry F) ((volume.restrict (Set.uIoc a b)).prod P) :=
    Integrable.mono' (integrable_const M) hF.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM p.1 p.2)
  rw [intervalIntegral_integral_swap h_int]
  have h2 : Integrable (fun x => ∫ B in a..b, F B x) P := by
    have := h_int.integral_prod_right
    simpa [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab] using this
  calc ∫ x, (∫ B in a..b, F B x) ∂P ≤ ∫ _x, c ∂P := integral_mono h2 (integrable_const c) h
    _ = c := by simp

end MeasureTheory
