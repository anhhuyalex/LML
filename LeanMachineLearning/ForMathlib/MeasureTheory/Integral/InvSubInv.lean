/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Comparing the integrals of reciprocals

If `‖X‖` and `‖Y‖` are bounded below by `η > 0` then
`∫ ‖X⁻¹ - Y⁻¹‖ ≤ η⁻² ∫ ‖X - Y‖`. With `Y` the mean of `X` (or any constant near it) this makes
the heuristic `E[1/X] ≈ 1/E[X]` quantitative.
-/

@[expose] public section

namespace MeasureTheory

variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedDivisionRing K] {X Y : Ω → K}

/-- `∫ ‖X⁻¹ - Y⁻¹‖ ≤ η⁻² ∫ ‖X - Y‖` when `‖X‖, ‖Y‖ ≥ η > 0`. -/
theorem integral_norm_inv_sub_inv_le {η : ℝ} (hη : 0 < η) (hX : ∀ᵐ ω ∂μ, η ≤ ‖X ω‖)
    (hY : ∀ᵐ ω ∂μ, η ≤ ‖Y ω‖) (h : Integrable (fun ω => ‖X ω - Y ω‖) μ) :
    ∫ ω, ‖(X ω)⁻¹ - (Y ω)⁻¹‖ ∂μ ≤ (η ^ 2)⁻¹ * ∫ ω, ‖X ω - Y ω‖ ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (h.const_mul _) ?_
  filter_upwards [hX, hY] with ω hx hy
  have hx0 : X ω ≠ 0 := norm_pos_iff.1 (hη.trans_le hx)
  have hy0 : Y ω ≠ 0 := norm_pos_iff.1 (hη.trans_le hy)
  rw [← dist_eq_norm, dist_inv_inv₀ hx0 hy0, dist_eq_norm, div_eq_inv_mul, sq]
  gcongr

end MeasureTheory
