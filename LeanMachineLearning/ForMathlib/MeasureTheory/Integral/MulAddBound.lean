/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Affine pointwise bounds pass through an integral

If `F ≤ a G + c` pointwise and both `F` and `G` are integrable for a probability measure, then
`∫ F ≤ a ∫ G + c`.

## Main declarations

* `MeasureTheory.integral_le_mul_integral_add`: the statement above.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Affine bounds pass through an integral.** For a probability measure `μ`, integrable
`F, G` and `F x ≤ a * G x + c` for all `x`, one has `∫ F ≤ a * ∫ G + c`. -/
theorem integral_le_mul_integral_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F G : α → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) {a c : ℝ}
    (h : ∀ x, F x ≤ a * G x + c) : ∫ x, F x ∂μ ≤ a * ∫ x, G x ∂μ + c := by
  have h1 := integral_mono hF ((hG.const_mul a).add (integrable_const c)) h
  have h2 := integral_add (hG.const_mul a) (integrable_const c)
  simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at h1 h2
  rw [h2] at h1
  exact h1

end MeasureTheory
