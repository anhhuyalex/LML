/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability of the logarithm of an exponential moment under a random measure

Let `G ω` be a probability measure that depends measurably on `ω`, and let `u s y` be a jointly
measurable function. Then `log ∫ s, exp (u s y) ∂G ω` is jointly measurable in `ω` and `y`, and its
mean over `y` is a measurable function of `ω`. For a Gibbs measure `G ω`, this is the change of the
free energy if a term `u · y` with an independent disorder `y` is added to the energy.

## Main results

* `ProbabilityTheory.measurable_log_integral_exp_of_measurable_measure`
* `ProbabilityTheory.integrable_log_integral_exp_prod`
* `ProbabilityTheory.measurable_integral_log_integral_exp`
* `ProbabilityTheory.abs_integral_log_integral_exp_le`
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {S Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Y]
  {G : Ω → Measure S} [∀ ω, IsProbabilityMeasure (G ω)] (hG : Measurable G) {u : S → Y → ℝ}
  (hu : Measurable (uncurry u))
include hG hu

/-- The logarithm of the exponential moment of `u · y` under a random probability measure `G ω` is
jointly measurable in `ω` and `y`. -/
theorem measurable_log_integral_exp_of_measurable_measure :
    Measurable fun p : Ω × Y => Real.log (∫ s, Real.exp (u s p.2) ∂G p.1) := by
  have : IsMarkovKernel (Kernel.mk G hG) := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (G ω))⟩
  exact (StronglyMeasurable.integral_kernel_prod_right'
    (κ := (Kernel.mk G hG).comap Prod.fst measurable_fst)
    (f := fun p : (Ω × Y) × S => Real.exp (u p.2 p.1.2))
    (hu.comp (by fun_prop : Measurable fun p : (Ω × Y) × S =>
      (p.2, p.1.2))).exp.stronglyMeasurable).measurable.log

/-- The logarithm of the exponential moment of a bounded function `u · y` under a random probability
measure is integrable in the pair of the measure and `y`. -/
theorem integrable_log_integral_exp_prod {C : ℝ} (hC : ∀ s y, |u s y| ≤ C) (μ : Measure (Ω × Y))
    [IsFiniteMeasure μ] :
    Integrable (fun p : Ω × Y => Real.log (∫ s, Real.exp (u s p.2) ∂G p.1)) μ :=
  .of_bound (measurable_log_integral_exp_of_measurable_measure hG hu).aestronglyMeasurable C
    (ae_of_all _ fun p => abs_log_integral_exp_le_of_ae_abs_le hu.of_uncurry_right.aemeasurable
      (ae_of_all _ fun s => hC s p.2))

/-- The mean over `y` of the logarithm of the exponential moment of `u · y` is a measurable function
of the random measure. -/
theorem measurable_integral_log_integral_exp (ρ : Measure Y) [SFinite ρ] :
    Measurable fun ω => ∫ y, Real.log (∫ s, Real.exp (u s y) ∂G ω) ∂ρ :=
  (measurable_log_integral_exp_of_measurable_measure hG hu).stronglyMeasurable.integral_prod_right'
    |>.measurable

omit [MeasurableSpace Ω] [∀ ω, IsProbabilityMeasure (G ω)] hG in
/-- The mean over `y` of the logarithm of the exponential moment of `u · y` is at most `sup |u|` in
absolute value. -/
theorem abs_integral_log_integral_exp_le (P : Measure S) [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ s y, |u s y| ≤ C) (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    |∫ y, Real.log (∫ s, Real.exp (u s y) ∂P) ∂ρ| ≤ C := by
  simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := fun y => Real.log (∫ s, Real.exp (u s y) ∂P))
      (ae_of_all ρ fun y => abs_log_integral_exp_le_of_ae_abs_le hu.of_uncurry_right.aemeasurable
        (ae_of_all _ fun s => hC s y))

end ProbabilityTheory
