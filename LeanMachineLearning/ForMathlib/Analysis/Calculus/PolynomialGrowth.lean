/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial growth from the growth of the derivative

`norm_le_mul_one_add_norm_pow_of_norm_fderiv_le`: a function on a real normed space whose derivative
has growth at most `(1 + ‖x‖) ^ k` has growth at most `(1 + ‖x‖) ^ (k + 1)`.
-/

@[expose] public section

/-- A function whose derivative has growth at most `(1 + ‖x‖) ^ k` has growth at most
`(1 + ‖x‖) ^ (k + 1)`. -/
theorem norm_le_mul_one_add_norm_pow_of_norm_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : Differentiable ℝ f) {C : ℝ} {k : ℕ} (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ k)
    (x : E) : ‖f x‖ ≤ (‖f 0‖ + C) * (1 + ‖x‖) ^ (k + 1) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (C := C * (1 + ‖x‖) ^ k) (fun y _ => hf y) (fun y hy => (hC y).trans (by
      have := mem_closedBall_zero_iff.1 hy
      gcongr)) (Metric.mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.2 le_rfl)
  rw [sub_zero] at h
  have h1 : 1 ≤ (1 + ‖x‖) ^ (k + 1) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have h2 : C * (1 + ‖x‖) ^ k * ‖x‖ ≤ C * (1 + ‖x‖) ^ (k + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  calc ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖f 0‖ * (1 + ‖x‖) ^ (k + 1) + C * (1 + ‖x‖) ^ (k + 1) :=
        add_le_add (le_mul_of_one_le_right (norm_nonneg _) h1) (h.trans h2)
    _ = (‖f 0‖ + C) * (1 + ‖x‖) ^ (k + 1) := by ring
