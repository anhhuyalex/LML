/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The square of a function and its norms

The norm in `L ^ (q / 2)` of the square of a function with values in `[0, ∞]` is the square of the
norm in `L ^ q` of this function.

## Main results

* `MeasureTheory.eLpNorm_sq_ofReal_half`: the equality of the norms.
* `MeasureTheory.integrable_of_lintegral_sq_ne_top`: a function with an integrable square is
  integrable on a finite measure space.
-/

public section

open scoped ENNReal

/-- The norm in `L ^ (q / 2)` of the square of `f` is the square of the norm of `f` in `L ^ q`. -/
theorem MeasureTheory.eLpNorm_sq_ofReal_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => f x ^ 2) (ENNReal.ofReal (q / 2)) μ = eLpNorm f (ENNReal.ofReal q) μ ^ 2 := by
  have h := eLpNorm_eNorm_rpow f hf.aestronglyMeasurable (p := ENNReal.ofReal (q / 2)) two_pos
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ two_ne_zero] at h
  simpa using h

/-- A real function on a finite measure space is integrable if the integral of its square is
finite. -/
theorem MeasureTheory.integrable_of_lintegral_sq_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (h : ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ ≠ ∞) : Integrable f μ :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ((lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _)).1 h)).integrable one_le_two
