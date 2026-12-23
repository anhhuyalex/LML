/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of functions at a bounded distance

If `‖f x - g x‖ ≤ ε x` for almost every `x`, then the integrals of `f` and `g` differ by at most
`∫ ε`. For functions of two variables it is enough that the partial integrals over the second
variable are close.

## Main declarations

* `MeasureTheory.norm_integral_sub_integral_le_of_norm_sub_le`: the bound for one variable.
* `MeasureTheory.norm_integral_sub_le_of_norm_sub_le`: the case where one function is constant.
* `MeasureTheory.norm_integral_integral_sub_le_of_forall_norm_sub_le`: the bound for iterated
  integrals.
-/

@[expose] public section

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}

/-- Two integrable functions at the distance `ε x` have integrals at a distance of at most `∫ ε`. -/
theorem norm_integral_sub_integral_le_of_norm_sub_le {f g : α → E} (hf : Integrable f μ)
    (hg : Integrable g μ) {ε : α → ℝ} (hε : Integrable ε μ) (h : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ ε x) :
    ‖∫ x, f x ∂μ - ∫ x, g x ∂μ‖ ≤ ∫ x, ε x ∂μ := by
  rw [← integral_sub hf hg]
  exact norm_integral_le_of_norm_le hε h

/-- A function which is close to a constant has an integral close to the constant. -/
theorem norm_integral_sub_le_of_norm_sub_le [CompleteSpace E] [IsProbabilityMeasure μ] {f : α → E}
    {c : E} (hf : AEStronglyMeasurable f μ) {ε : α → ℝ} (hε : Integrable ε μ)
    (h : ∀ᵐ x ∂μ, ‖f x - c‖ ≤ ε x) : ‖∫ x, f x ∂μ - c‖ ≤ ∫ x, ε x ∂μ := by
  have hi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      (hε.mono' (hf.sub aestronglyMeasurable_const) h).add (integrable_const c)
  simpa using norm_integral_sub_integral_le_of_norm_sub_le hi (integrable_const c) hε h

/-- If the partial integrals of `F` and `G` over the second variable are at the distance `ε x`, then
the iterated integrals are at a distance of at most `∫ ε`. -/
theorem norm_integral_integral_sub_le_of_forall_norm_sub_le [SFinite ν] {F G : α × β → E}
    (hF : Integrable F (μ.prod ν)) (hG : Integrable G (μ.prod ν)) {ε : α → ℝ}
    (hε : Integrable ε μ) (h : ∀ x, ‖∫ y, F (x, y) ∂ν - ∫ y, G (x, y) ∂ν‖ ≤ ε x) :
    ‖∫ x, ∫ y, F (x, y) ∂ν ∂μ - ∫ x, ∫ y, G (x, y) ∂ν ∂μ‖ ≤ ∫ x, ε x ∂μ :=
  norm_integral_sub_integral_le_of_norm_sub_le hF.integral_prod_left hG.integral_prod_left hε
    (ae_of_all _ h)

end MeasureTheory
