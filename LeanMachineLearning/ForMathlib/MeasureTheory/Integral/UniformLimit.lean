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

Let `f i` be integrable functions on a finite measure space with `‖g x - f i x‖ ≤ ε i` for almost
every `x`, where `ε i → 0` along some filter. Then `g` is integrable, and for a probability measure
the integral of `g` is within `ε i` of the integral of `f i`. The measurability of `g` is a
conclusion: this is useful if `g` is an iterated integral and the `f i` are known to be measurable.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

variable {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι}
  [l.NeBot] {f : ι → α → E} {g : α → E} {ε : ι → ℝ}

/-- A uniform limit of integrable functions on a finite measure space is integrable. -/
theorem integrable_of_forall_norm_sub_le [IsFiniteMeasure μ]
    (hε : Tendsto ε l (𝓝 0)) (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ i, ∀ᵐ x ∂μ, ‖g x - f i x‖ ≤ ε i) : Integrable g μ := by
  choose φ hφ using fun n : ℕ => (hε.eventually_le_const (Nat.one_div_pos_of_nat (n := n))).exists
  have hg : AEStronglyMeasurable g μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf (φ n)).aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.2 fun n => h (φ n)] with x hx
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_sub_rev _ _).trans_le ((hx n).trans (hφ n)))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ((hf (φ 0)).add (.of_bound (hg.sub (hf (φ 0)).aestronglyMeasurable) _ (h (φ 0)))).congr
    (ae_of_all _ fun x => add_sub_cancel _ _)

/-- For a probability measure, the integral of a uniform limit is as close to the integrals of the
approximations as the functions are. -/
theorem norm_integral_sub_le_of_forall_norm_sub_le [NormedSpace ℝ E] [IsProbabilityMeasure μ]
    (hε : Tendsto ε l (𝓝 0)) (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ i, ∀ᵐ x ∂μ, ‖g x - f i x‖ ≤ ε i) (i : ι) :
    ‖∫ x, g x ∂μ - ∫ x, f i x ∂μ‖ ≤ ε i := by
  rw [← integral_sub (integrable_of_forall_norm_sub_le hε hf h) (hf i)]
  simpa using norm_integral_le_of_norm_le_const (h i)

end MeasureTheory
