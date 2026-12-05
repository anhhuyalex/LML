/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The quadratic form of a bounded operator near a point

For a continuous linear map `T` on a real inner product space with `‖T‖ ≤ θ`, the quadratic form
`z ↦ ⟪z, T z⟫` moves away from its value at `c` by at most `θ (2 ‖c‖ ‖z - c‖ + ‖z - c‖²)`.

* `real_inner_apply_self_le_of_opNorm_le`: the upper bound.
-/

@[expose] public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The quadratic form near a point.** If `‖T‖ ≤ θ`, then
`⟪z, T z⟫ ≤ ⟪c, T c⟫ + θ (2 ‖c‖ ‖z - c‖ + ‖z - c‖²)`, by expanding `z = c + (z - c)` and bounding
each cross term by `θ ‖x‖ ‖y‖`. -/
theorem real_inner_apply_self_le_of_opNorm_le (T : E →L[ℝ] E) {θ : ℝ} (hT : ‖T‖ ≤ θ) (c z : E) :
    ⟪z, T z⟫ ≤ ⟪c, T c⟫ + θ * (2 * ‖c‖ * ‖z - c‖ + ‖z - c‖ ^ 2) := by
  have hexp : ⟪z, T z⟫ = ⟪c, T c⟫ + ⟪c, T (z - c)⟫ + ⟪z - c, T c⟫ + ⟪z - c, T (z - c)⟫ := by
    conv_lhs => rw [show z = c + (z - c) by abel]
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  have hb : ∀ x y : E, ⟪x, T y⟫ ≤ θ * (‖x‖ * ‖y‖) := fun x y =>
    (real_inner_le_norm _ _).trans <| by
      calc ‖x‖ * ‖T y‖ ≤ ‖x‖ * (θ * ‖y‖) := mul_le_mul_of_nonneg_left
            ((T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)
        _ = θ * (‖x‖ * ‖y‖) := by ring
  rw [hexp]
  have h1 := hb c (z - c)
  have h2 := hb (z - c) c
  have h3 := hb (z - c) (z - c)
  nlinarith [h1, h2, h3]
