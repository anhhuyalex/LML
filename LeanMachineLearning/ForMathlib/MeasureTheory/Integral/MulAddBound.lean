/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Affine pointwise bounds pass through an integral

If `F ≤ a G + c` almost everywhere and both `F` and `G` are integrable for a finite measure `μ`,
then `∫ F ≤ a ∫ G + μ(univ) c`; for a probability measure this is `∫ F ≤ a ∫ G + c`.

## Main declarations

* `MeasureTheory.integral_le_mul_integral_add_mul_measureReal`: the finite-measure, almost
  everywhere statement;
* `MeasureTheory.integral_le_mul_integral_add`: the probability-measure case.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Affine bounds pass through an integral.** For a finite measure `μ`, integrable `F, G` and
`F x ≤ a * G x + c` almost everywhere, one has `∫ F ≤ a * ∫ G + μ.real univ * c`. -/
theorem integral_le_mul_integral_add_mul_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F G : α → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) {a c : ℝ} (h : ∀ᵐ x ∂μ, F x ≤ a * G x + c) :
    ∫ x, F x ∂μ ≤ a * ∫ x, G x ∂μ + μ.real Set.univ * c := by
  have h1 := integral_mono_ae hF ((hG.const_mul a).add (integrable_const c)) h
  have h2 := integral_add (hG.const_mul a) (integrable_const c)
  simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul] at h1 h2
  rw [h2] at h1
  exact h1

/-- **Affine bounds pass through an integral.** For a probability measure `μ`, integrable
`F, G` and `F x ≤ a * G x + c` for all `x`, one has `∫ F ≤ a * ∫ G + c`. -/
theorem integral_le_mul_integral_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F G : α → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) {a c : ℝ}
    (h : ∀ x, F x ≤ a * G x + c) : ∫ x, F x ∂μ ≤ a * ∫ x, G x ∂μ + c := by
  simpa only [probReal_univ, one_mul] using
    integral_le_mul_integral_add_mul_measureReal hF hG (ae_of_all _ h)

end MeasureTheory
