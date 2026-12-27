/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Tilting a measure with an exponential density

`MeasureTheory.Measure.tilted_withDensity_exp`: tilting `μ.withDensity (exp h)` by `E` is tilting
`μ` by `h + E`. This is how an external field `h` is absorbed into the base measure of a Gibbs
law (a spin law with density `exp (∑ σ_i b_i)` for counting measure on the spins).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- **An exponential density is a tilt of the base measure.** For a measurable `h` and any `E`,
tilting `μ.withDensity (exp h)` by `E` equals tilting `μ` by `h + E`. The normalizers agree. If
`exp (h + E)` is not integrable, then both sides are `0`. -/
theorem Measure.tilted_withDensity_exp (μ : Measure α) {h : α → ℝ} (hh : Measurable h)
    {E : α → ℝ} :
    (μ.withDensity fun x => ENNReal.ofReal (Real.exp (h x))).tilted E =
      μ.tilted fun x => h x + E x := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (h x)) :=
    (Real.measurable_exp.comp hh).ennreal_ofReal
  have hZ : ∫ x, Real.exp (E x) ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (h x))) =
      ∫ x, Real.exp (h x + E x) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_add]
  have hg : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (E x) /
      ∫ x, Real.exp (h x + E x) ∂μ)) μ := by
    by_cases hi : Integrable (fun x => Real.exp (h x + E x)) μ
    · have hE : AEMeasurable E μ := by
        simpa only [Pi.sub_def, Real.log_exp, add_sub_cancel_left] using
          hi.aemeasurable.log.sub hh.aemeasurable
      exact (hE.exp.div_const _).ennreal_ofReal
    · simp [integral_undef hi]
  rw [Measure.tilted_eq_withDensity_ofReal, Measure.tilted_eq_withDensity_ofReal, hZ,
    ← withDensity_mul₀ hm.aemeasurable hg]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add, mul_div_assoc]

end MeasureTheory
