/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Adding a constant under the integral of a probability measure

For a probability measure, `∫ (c + f) = c + ∫ f`, `∫ (f + c) = ∫ f + c`, `∫ (f - c) = ∫ f - c` and
`∫ (c - f) = c - ∫ f`.
-/

@[expose] public section

open MeasureTheory

/-- Integrating a constant plus an integrable function over a probability measure preserves the
constant. -/
@[simp] theorem integral_const_add_of_isProbabilityMeasure
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ] (c : E) (f : X → E)
    (hf : Integrable f μ) :
    ∫ x, c + f x ∂μ = c + ∫ x, f x ∂μ := by
  rw [integral_add (integrable_const c) hf, integral_const, probReal_univ, one_smul]

/-- Integrating an integrable function plus a constant over a probability measure preserves the
constant. -/
@[simp] theorem integral_add_const_of_isProbabilityMeasure
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (c : E)
    (hf : Integrable f μ) :
    ∫ x, f x + c ∂μ = (∫ x, f x ∂μ) + c := by
  simpa only [add_comm] using integral_const_add_of_isProbabilityMeasure μ c f hf

/-- Integrating an integrable function minus a constant over a probability measure preserves
the constant. -/
@[simp] theorem integral_sub_const_of_isProbabilityMeasure
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (c : E)
    (hf : Integrable f μ) :
    ∫ x, f x - c ∂μ = (∫ x, f x ∂μ) - c := by
  simpa only [sub_eq_add_neg] using integral_add_const_of_isProbabilityMeasure μ f (-c) hf

/-- Integrating a constant minus an integrable function over a probability measure preserves the
constant. -/
@[simp] theorem integral_const_sub_of_isProbabilityMeasure
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ] (c : E) (f : X → E)
    (hf : Integrable f μ) :
    ∫ x, c - f x ∂μ = c - ∫ x, f x ∂μ := by
  rw [integral_sub (integrable_const c) hf, integral_const, probReal_univ, one_smul]
