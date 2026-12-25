/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import TauCeti.Statistics.Nonparametric.GaussianSequence.SoftThreshold

/-!
# Subgradients of the absolute value and soft thresholding

A number `g` is a subgradient of `κ |·|` at `x` if and only if `x` is a fixed point of the
proximal gradient step `x ↦ softThreshold (η κ) (x + η g)`, for any step size `η > 0`.

## Main results

* `forall_mul_abs_add_le_iff_eq_softThreshold`: the fixed-point form of the subgradient
  inequality.
-/

@[expose] public section

open TauCeti

/-- A coordinate of the subgradient furnished by soft thresholding has magnitude at least `r ≤ 1`
exactly when the input magnitude is at least `r * θ`. -/
theorem le_abs_div_sub_softThreshold_iff {θ r : ℝ} (hθ : 0 < θ) (hr : r ≤ 1) (u : ℝ) :
    r ≤ |(u - softThreshold θ u) / θ| ↔ r * θ ≤ |u| := by
  rw [abs_div, abs_of_pos hθ, le_div_iff₀ hθ, sub_softThreshold_eq_max_min hθ.le,
    abs_max_neg_min_eq_min_abs hθ.le, le_min_iff]
  exact and_iff_right (by simpa using mul_le_mul_of_nonneg_right hr hθ.le)


/-- **The subgradients of `κ |·|` are the fixed points of soft thresholding.** -/
theorem forall_mul_abs_add_le_iff_eq_softThreshold {κ η g x : ℝ} (hκ : 0 ≤ κ) (hη : 0 < η) :
    (∀ b, κ * |x| + g * (b - x) ≤ κ * |b|) ↔ x = softThreshold (η * κ) (x + η * g) := by
  rw [eq_softThreshold_iff (mul_nonneg hη.le hκ), add_sub_cancel_left]
  have hsign : Real.sign x * x = |x| := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
    · rw [mul_zero, abs_zero]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  constructor
  · intro h
    have h0 := h 0
    have h2 := h (2 * x)
    rw [abs_zero, mul_zero, zero_sub, mul_neg] at h0
    rw [abs_mul, abs_two, show 2 * x - x = x by ring] at h2
    have hg : g * x = κ * |x| := le_antisymm (by linarith) (by linarith)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have : g = κ * Real.sign x := by
        refine mul_right_cancel₀ hx (hg.trans ?_)
        rw [mul_assoc, hsign]
      rw [this, mul_assoc]
    · subst hx
      have h1 := h 1
      have h3 := h (-1)
      simp only [abs_zero, mul_zero, zero_add, sub_zero, abs_one, abs_neg, mul_one, mul_neg]
        at h1 h3
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, h1⟩) hη.le
  · rintro ⟨h1, h2⟩ b
    have hg : |g| ≤ κ ∧ g * x = κ * |x| := by
      rcases eq_or_ne x 0 with hx | hx
      · have h := h2 hx
        rw [abs_mul, abs_of_pos hη] at h
        exact ⟨le_of_mul_le_mul_left h hη, by simp [hx]⟩
      · have hg : g = κ * Real.sign x := mul_left_cancel₀ hη.ne' (by rw [h1 hx, mul_assoc])
        refine ⟨?_, ?_⟩
        · rw [hg, abs_mul, abs_of_nonneg hκ]
          refine mul_le_of_le_one_right hκ ?_
          rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]
        · rw [hg, mul_assoc, hsign]
    have hb : g * b ≤ κ * |b| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hg.1 (abs_nonneg _))
    rw [mul_sub]
    linarith [hg.2]
