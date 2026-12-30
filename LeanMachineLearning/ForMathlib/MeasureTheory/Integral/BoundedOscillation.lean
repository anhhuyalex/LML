/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

import Mathlib.Tactic.Linarith

/-!
# Integrability from a bound on the oscillation

A measurable function `f` for which `f x - f y` is bounded, by a constant or by an integrable
function of `x`, is integrable for every finite measure. No bound on the values of `f` is needed.

## Main results

* `MeasureTheory.integrable_of_ae_forall_sub_le`: the criterion.
-/

public section

namespace MeasureTheory

/-- A function whose decrease from almost every point is bounded by an integrable function of this
point is integrable for a finite measure. -/
theorem integrable_of_ae_forall_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} (hf : AEMeasurable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ∀ y, f x - f y ≤ g x) : Integrable f μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact integrable_zero_measure
  obtain ⟨x₀, hx₀⟩ := h.exists
  refine Integrable.mono' (hg.abs.add (integrable_const (|f x₀| + |g x₀|)))
    hf.aestronglyMeasurable (h.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  constructor <;>
  linarith [hx x₀, hx₀ x, le_abs_self (g x), le_abs_self (g x₀), le_abs_self (f x₀),
    neg_abs_le (f x₀), abs_nonneg (g x), abs_nonneg (g x₀)]

end MeasureTheory
