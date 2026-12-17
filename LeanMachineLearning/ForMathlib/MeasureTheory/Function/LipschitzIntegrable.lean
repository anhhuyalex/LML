/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Lipschitz functions of integrable functions

A Lipschitz function grows at most linearly, so for a finite measure its composition with an
integrable function is integrable. Mathlib has `LipschitzWith.comp_memLp` for Lipschitz functions
that vanish at `0`, where the measure can be infinite.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace LipschitzWith

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {φ : E → F} {K : ℝ≥0}

/-- A `K`-Lipschitz function satisfies `‖φ z‖ ≤ ‖φ 0‖ + K ‖z‖`. -/
theorem norm_le_add_mul_norm (hφ : LipschitzWith K φ) (z : E) : ‖φ z‖ ≤ ‖φ 0‖ + K * ‖z‖ := by
  have h := hφ.norm_sub_le z 0
  rw [sub_zero] at h
  calc ‖φ z‖ = ‖φ 0 + (φ z - φ 0)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl h)

/-- A Lipschitz function of an integrable function is integrable for a finite measure. -/
theorem integrable_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (hφ : LipschitzWith K φ) {f : α → E} (hf : Integrable f μ) : Integrable (fun x => φ (f x)) μ :=
  ((integrable_const ‖φ 0‖).add (hf.norm.const_mul K)).mono'
    (hφ.continuous.comp_aestronglyMeasurable hf.1) (ae_of_all _ fun _ => hφ.norm_le_add_mul_norm _)

end LipschitzWith
