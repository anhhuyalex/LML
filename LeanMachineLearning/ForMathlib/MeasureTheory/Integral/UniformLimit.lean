/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Uniform limits of integrable functions

Let `f n` be integrable functions on a finite measure space with `‖g x - f n x‖ ≤ ε n` for almost
every `x`, where `ε n → 0`. Then `g` is integrable, and for a probability measure the integral of
`g` is within `ε n` of the integral of `f n`. The measurability of `g` is a conclusion: this is
useful if `g` is an iterated integral and the `f n` are known to be measurable.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → α → E}
  {g : α → E} {ε : ℕ → ℝ}

/-- A uniform limit of integrable functions on a finite measure space is integrable. -/
theorem integrable_of_forall_norm_sub_le [IsFiniteMeasure μ]
    (hε : Tendsto ε atTop (𝓝 0)) (hf : ∀ n, Integrable (f n) μ)
    (h : ∀ n, ∀ᵐ x ∂μ, ‖g x - f n x‖ ≤ ε n) : Integrable g μ := by
  have hg : AEStronglyMeasurable g μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.2 h] with x hx
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_sub_rev _ _).trans_le (hx n)) hε)
  exact ((hf 0).add (.of_bound (hg.sub (hf 0).aestronglyMeasurable) _ (h 0))).congr
    (ae_of_all _ fun x => add_sub_cancel _ _)

/-- For a probability measure, the integral of a uniform limit is as close to the integrals of the
approximations as the functions are. -/
theorem norm_integral_sub_le_of_forall_norm_sub_le [NormedSpace ℝ E] [IsProbabilityMeasure μ]
    (hε : Tendsto ε atTop (𝓝 0)) (hf : ∀ n, Integrable (f n) μ)
    (h : ∀ n, ∀ᵐ x ∂μ, ‖g x - f n x‖ ≤ ε n) (n : ℕ) :
    ‖∫ x, g x ∂μ - ∫ x, f n x ∂μ‖ ≤ ε n := by
  rw [← integral_sub (integrable_of_forall_norm_sub_le hε hf h) (hf n)]
  simpa using norm_integral_le_of_norm_le_const (h n)

end MeasureTheory
