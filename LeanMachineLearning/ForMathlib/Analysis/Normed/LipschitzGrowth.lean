/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear growth of Lipschitz functions

A Lipschitz map grows at most linearly, with a constant that also controls the value at zero.
The real-valued corollary produces the lower bound `-D' * (1 + |x|) ≤ u x` from a bounded
derivative.
-/

@[expose] public section

open scoped NNReal

/-- A Lipschitz map satisfies `‖f x‖ ≤ C * (1 + ‖x‖)` with `C = max K ‖f 0‖`. -/
theorem LipschitzWith.norm_le_max_mul_one_add_norm {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (x : E) :
    ‖f x‖ ≤ max (K : ℝ) ‖f 0‖ * (1 + ‖x‖) := by
  have h : ‖f x - f 0‖ ≤ K * ‖x‖ := by simpa using hf.norm_sub_le x 0
  have h1 := norm_le_norm_add_norm_sub' (f x) (f 0)
  have h2 : (K : ℝ) * ‖x‖ ≤ max (K : ℝ) ‖f 0‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  linarith [le_max_right (K : ℝ) ‖f 0‖]

/-- A bounded derivative gives a Lipschitz bound, for `f : 𝕜 → G` with `𝕜` an `RCLike` field
and `G` a normed space over it. -/
theorem norm_sub_le_mul_norm_sub_of_norm_deriv_le {𝕜 G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : 𝕜 → G} {D : ℝ} (hf : Differentiable 𝕜 f)
    (hD : ∀ x, ‖deriv f x‖ ≤ D) (a b : 𝕜) : ‖f a - f b‖ ≤ D * ‖a - b‖ :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hf z) (fun z _ => hD z)
    (Set.mem_univ b) (Set.mem_univ a)

/-- A bounded derivative gives a Lipschitz bound in absolute value form. Real case of
`norm_sub_le_mul_norm_sub_of_norm_deriv_le`. -/
theorem abs_sub_le_mul_abs_sub_of_abs_deriv_le {f : ℝ → ℝ} {D : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (a b : ℝ) : |f a - f b| ≤ D * |a - b| :=
  norm_sub_le_mul_norm_sub_of_norm_deriv_le hf hD a b

/-- A differentiable function with `|U'| ≤ D` has the Lipschitz constant `D`. -/
theorem Differentiable.lipschitzWith_of_abs_deriv_le {U : ℝ → ℝ} (hU : Differentiable ℝ U) {D : ℝ}
    (hD : ∀ x, |deriv U x| ≤ D) : LipschitzWith D.toNNReal U :=
  .of_dist_le_mul fun x y => by
    rw [Real.coe_toNNReal D ((abs_nonneg _).trans (hD 0))]
    exact abs_sub_le_mul_abs_sub_of_abs_deriv_le hU hD x y

/-- A function with a bounded derivative has a linear lower bound, after enlarging the
constant. -/
theorem exists_ge_neg_mul_one_add_abs_of_abs_deriv_le {u : ℝ → ℝ} {D : ℝ}
    (hu : Differentiable ℝ u) (hD : ∀ x, |deriv u x| ≤ D) :
    ∃ D' : ℝ, D ≤ D' ∧ ∀ x, -D' * (1 + |x|) ≤ u x := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  refine ⟨max D |u 0|, le_max_left _ _, fun x => ?_⟩
  have h := (hu.lipschitzWith_of_abs_deriv_le hD).norm_le_max_mul_one_add_norm x
  simp only [Real.norm_eq_abs, Real.coe_toNNReal D hD0] at h
  rw [neg_mul]
  exact neg_le_of_abs_le h

/-- A bound `|f x - f 0| ≤ D * ‖x‖` and the lower bound `-D` at zero give the linear lower bound
`-D * (1 + ‖x‖)` with the same constant. No regularity of `f` is used. -/
theorem neg_mul_one_add_norm_le_of_abs_sub_apply_zero_le {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {D : ℝ} (hf : ∀ x, |f x - f 0| ≤ D * ‖x‖) (h0 : -D ≤ f 0) (x : E) :
    -D * (1 + ‖x‖) ≤ f x := by
  linarith [neg_le_of_abs_le (hf x)]

/-- A derivative bounded by `D` and the lower bound `-D` at zero give the linear lower bound
`-D * (1 + |x|)` with the same constant. -/
theorem neg_mul_one_add_abs_le_of_abs_deriv_le {u : ℝ → ℝ} {D : ℝ} (hu : Differentiable ℝ u)
    (hD : ∀ x, |deriv u x| ≤ D) (h0 : -D ≤ u 0) (x : ℝ) : -D * (1 + |x|) ≤ u x :=
  neg_mul_one_add_norm_le_of_abs_sub_apply_zero_le
    (fun y => by simpa only [sub_zero, Real.norm_eq_abs] using
      abs_sub_le_mul_abs_sub_of_abs_deriv_le hu hD y 0) h0 x
