/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithm of the average of a bounded positive function

If `e^{-S} ≤ g ≤ e^S` then the average of `g` against a probability measure lies in
`[e^{-S}, e^S]`, so its logarithm is bounded by `S` in absolute value.
-/

@[expose] public section

open MeasureTheory Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {G : Measure α} [IsProbabilityMeasure G] {g : α → ℝ}
  {S : ℝ}

/-- The average of a function with values in `[e^{-S}, e^S]` lies in `[e^{-S}, e^S]`. -/
theorem integral_mem_Icc_exp_of_bounds (h0 : ∀ a, exp (-S) ≤ g a) (hS : ∀ a, g a ≤ exp S)
    (hg : Integrable g G) : exp (-S) ≤ ∫ a, g a ∂G ∧ ∫ a, g a ∂G ≤ exp S := by
  constructor
  · calc exp (-S) = ∫ _a, exp (-S) ∂G := by simp
      _ ≤ ∫ a, g a ∂G := integral_mono (integrable_const _) hg h0
  · calc ∫ a, g a ∂G ≤ ∫ _a, exp S ∂G := integral_mono hg (integrable_const _) hS
      _ = exp S := by simp

/-- **The logarithm of the average of a function with values in `[e^{-S}, e^S]`** is at most `S`
in absolute value. -/
theorem abs_log_integral_le_of_bounds (h0 : ∀ a, exp (-S) ≤ g a) (hS : ∀ a, g a ≤ exp S)
    (hg : Integrable g G) : |log (∫ a, g a ∂G)| ≤ S := by
  obtain ⟨h1, h2⟩ := integral_mem_Icc_exp_of_bounds h0 hS hg
  rw [abs_le]
  constructor
  · have := Real.log_le_log (exp_pos _) h1
    rw [Real.log_exp] at this; linarith
  · have := Real.log_le_log ((exp_pos _).trans_le h1) h2
    rw [Real.log_exp] at this; exact this

end MeasureTheory
