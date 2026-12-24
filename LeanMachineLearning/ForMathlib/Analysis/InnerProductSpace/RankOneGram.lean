/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operators with a Gram operator of rank one

Let `T : E → F` be a bounded operator between Hilbert spaces and `u` a unit vector of `F`. If
`T ∘ T†` is a multiple of the projection onto `u`, then `T` has rank one: `T x = ⟪T† u, x⟫ • u`.
-/

public section

open ContinuousLinearMap InnerProductSpace RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F} {c : 𝕜} {u : F}

/-- If `T ∘ T†` is a multiple of the projection onto a unit vector `u`, then `T` is the operator of
rank one `x ↦ ⟪T† u, x⟫ • u`. -/
theorem ContinuousLinearMap.eq_rankOne_of_comp_adjoint_eq (hu : ‖u‖ = 1)
    (h : T ∘L adjoint T = c • rankOne 𝕜 u u) : T = rankOne 𝕜 u (adjoint T u) := by
  have h0 (x : F) (hx : inner 𝕜 u x = 0) : adjoint T x = 0 := by
    have h1 : T (adjoint T x) = 0 := by simpa [hx] using DFunLike.congr_fun h x
    rw [← inner_self_eq_zero (𝕜 := 𝕜), adjoint_inner_left, h1, inner_zero_right]
  have h2 : adjoint T = rankOne 𝕜 (adjoint T u) u := by
    ext x
    have h3 := h0 (x - inner 𝕜 u x • u) (by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
      simp)
    rw [map_sub, map_smul, sub_eq_zero] at h3
    simpa using h3
  simpa using congrArg adjoint h2

/-- If `T ∘ T†` is `r ^ 2` times the projection onto a unit vector `u`, then `‖T† u‖ = r`. -/
theorem ContinuousLinearMap.norm_adjoint_apply_of_comp_adjoint_eq {r : ℝ} (hr : 0 ≤ r)
    (hu : ‖u‖ = 1) (h : T ∘L adjoint T = ((r ^ 2 : ℝ) : 𝕜) • rankOne 𝕜 u u) :
    ‖adjoint T u‖ = r := by
  have h1 : T (adjoint T u) = ((r ^ 2 : ℝ) : 𝕜) • u := by
    simpa [inner_self_eq_norm_sq_to_K, hu] using DFunLike.congr_fun h u
  have h2 : ‖adjoint T u‖ ^ 2 = r ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), adjoint_inner_left, h1]
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 h2
