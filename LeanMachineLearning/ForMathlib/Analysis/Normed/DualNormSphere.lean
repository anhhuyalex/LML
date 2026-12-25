/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# The norm of a real linear form from an upper bound on a sphere

Mathlib bounds the norm of a linear form `g` by a bound of `‖g w‖` on a sphere
(`LinearMap.bound_of_sphere_bound`). For a real form, an upper bound of `g w` is sufficient, because
the sphere is symmetric.
-/

@[expose] public section

/-- A continuous linear functional which is at most `C` on the sphere of radius `ρ > 0` has norm at
most `C / ρ`. The maximum with `0` is necessary only for the trivial space, where the sphere is
empty. -/
theorem ContinuousLinearMap.norm_le_max_div_of_forall_norm_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E →L[ℝ] ℝ} {ρ C : ℝ} (hρ : 0 < ρ) (h : ∀ w, ‖w‖ = ρ → g w ≤ C) :
    ‖g‖ ≤ max 0 (C / ρ) := by
  refine g.opNorm_le_bound (le_max_left _ _) fun z => ?_
  refine (LinearMap.bound_of_sphere_bound hρ C (g : E →ₗ[ℝ] ℝ) (fun w hw => ?_) z).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
  have hw : ‖w‖ = ρ := by simpa using hw
  exact abs_le'.2 ⟨h w hw, by simpa using h (-w) (by rwa [norm_neg])⟩
