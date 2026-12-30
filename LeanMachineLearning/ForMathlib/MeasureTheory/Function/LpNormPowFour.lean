/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Fourth moments from a bound for the norm in `L⁴`

Moment inequalities of Efron-Stein type have the form `‖g‖_q ^ 2 ≤ C ‖V‖_{q / 2}`. This file states
the case `q = 4` with integrals: `∫ g ^ 4 ≤ C² ∫ V ^ 2`.

## Main results

* `MeasureTheory.lintegral_pow_four_le_of_eLpNorm_sq_le`: the bound for the fourth moment.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **The fourth moment from a bound in `L⁴`.** If `‖g‖₄ ^ 2 ≤ C ‖V‖₂` for a real function `V` with
an integrable square, then `∫ g ^ 4 ≤ C² ∫ V ^ 2`. -/
theorem lintegral_pow_four_le_of_eLpNorm_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g V : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (hVm : AEStronglyMeasurable V μ)
    (hV : Integrable (fun x => V x ^ 2) μ) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm g 4 μ ^ 2 ≤ ENNReal.ofReal C * eLpNorm V 2 μ) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 4) ∂μ ≤ ENNReal.ofReal (C ^ 2 * ∫ x, V x ^ 2 ∂μ) := by
  have h4 : ∫⁻ x, ENNReal.ofReal (g x ^ 4) ∂μ = eLpNorm g 4 μ ^ 4 := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 4) (by norm_num) hg
    norm_num at h1
    rw [h1]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      (show Even 4 by decide).pow_abs]
  have h2 : ENNReal.ofReal (∫ x, V x ^ 2 ∂μ) = eLpNorm V 2 μ ^ 2 := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hVm
    norm_num at h1
    rw [h1, ofReal_integral_eq_lintegral_ofReal hV (.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h4, ENNReal.ofReal_mul (sq_nonneg _), h2]
  rw [ENNReal.ofReal_pow hC, ← mul_pow]
  calc eLpNorm g 4 μ ^ 4 = (eLpNorm g 4 μ ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_left h 2

end MeasureTheory
