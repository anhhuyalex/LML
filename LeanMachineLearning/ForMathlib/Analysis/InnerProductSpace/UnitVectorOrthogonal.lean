/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Coordinates along a unit vector

For a unit vector `e` and `y` in the orthogonal complement of `e`, the inner product of `e` with
`s • e + y` is `s`.
-/

public section

open scoped InnerProductSpace

/-- The coordinate along the unit vector `e` of `s • e + y` with `y` orthogonal to `e` is `s`. -/
theorem inner_smul_self_add_coe_orthogonal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {e : E} (he : ‖e‖ = 1) (s : 𝕜) (y : (𝕜 ∙ e)ᗮ) :
    ⟪e, s • e + (y : E)⟫_𝕜 = s := by
  have hy : ⟪e, (y : E)⟫_𝕜 = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.property
  rw [inner_add_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one he, hy]
  simp
