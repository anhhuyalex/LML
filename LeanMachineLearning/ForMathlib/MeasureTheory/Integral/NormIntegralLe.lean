/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean of a bounded function

If `‖f‖ ≤ C` almost everywhere for a probability measure, then the norm of the mean of `f` is at
most `C`. This is Mathlib's `norm_integral_le_of_norm_le_const` without the factor `μ.real univ`.
For a bound at every point see also `norm_integral_le_of_forall_norm_le`, which allows the zero
measure.

## Main results

* `MeasureTheory.norm_integral_le_of_ae_norm_le`
* `MeasureTheory.integral_le_add_of_lintegral_ofReal_sub_le`: if the mean of the positive part of
  `G - c` is at most `δ`, then the mean of `G` is at most `c + δ`.
-/

public section

namespace MeasureTheory

/-- **A bound that holds almost everywhere is a bound of the mean** for a probability measure. No
measurability is needed. -/
theorem norm_integral_le_of_ae_norm_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E} {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

/-- **A bound of the mean by the mean excess.** If the mean of the positive part of `G - c` is at
most `δ`, for a probability measure and an integrable `G`, then the mean of `G` is at most
`c + δ`. -/
theorem integral_le_add_of_lintegral_ofReal_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ} (hG : Integrable G P) {c δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∫⁻ ω, ENNReal.ofReal (G ω - c) ∂P ≤ ENNReal.ofReal δ) : ∫ ω, G ω ∂P ≤ c + δ := by
  have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f := fun ω => G ω - c)
    (hG.sub (integrable_const c))
  rw [integral_sub hG (integrable_const _), integral_const, probReal_univ, one_smul] at h1
  have h2 := ENNReal.toReal_nonneg (a := ∫⁻ ω, ENNReal.ofReal (-(G ω - c)) ∂P)
  have h3 := ENNReal.toReal_le_of_le_ofReal hδ h
  linarith

end MeasureTheory
