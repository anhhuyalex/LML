/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Jensen's inequality for the reciprocal of a shifted function

`MeasureTheory.inv_add_integral_le_integral_inv_add`: `(a + ∫ f)⁻¹ ≤ ∫ (a + f)⁻¹` for `a > 0` and a
nonnegative integrable function `f`. The shift makes the reciprocal bounded, so its integrability is
a conclusion and not an assumption.
-/

@[expose] public section

namespace MeasureTheory

/-- Jensen's inequality for the reciprocal of a positive constant plus a nonnegative integrable
function: `(a + ∫ f)⁻¹ ≤ ∫ (a + f)⁻¹`, and the right-hand side is the integral of an integrable
function. -/
theorem inv_add_integral_le_integral_inv_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (h0 : ∀ᵐ w ∂P, 0 ≤ f w)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun w => (a + f w)⁻¹) P ∧ (a + ∫ w, f w ∂P)⁻¹ ≤ ∫ w, (a + f w)⁻¹ ∂P := by
  have hfi : Integrable (fun w => (a + f w)⁻¹) P :=
    (integrable_const a⁻¹).mono' (hf.aemeasurable.const_add a).inv.aestronglyMeasurable
      (h0.mono fun w hw => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_anti₀ ha (le_add_of_nonneg_right hw))
  have h := inv_integral_le_integral_inv (h0.mono fun _ hw => add_pos_of_pos_of_nonneg ha hw) hfi
  rw [integral_add (integrable_const a) hf, integral_const, probReal_univ, one_smul] at h
  exact ⟨hfi, h⟩

end MeasureTheory
