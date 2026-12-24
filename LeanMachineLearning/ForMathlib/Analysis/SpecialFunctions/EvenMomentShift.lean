/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates

/-! # Even powers under small perturbations -/

@[expose] public section

/-- If `|x - y| ≤ L / s` with `s ≥ 1`, then `x²ᵏ` is at most `2²ᵏ⁻¹` times `y²ᵏ + L²ᵏ / sᵏ`. After
taking expectations, a perturbation of size `L / s` preserves an even-moment bound of order
`s⁻ᵏ`. -/
theorem pow_two_mul_le_of_abs_sub_le {k : ℕ} {s L x y : ℝ} (hs : 1 ≤ s) (h : |x - y| ≤ L / s) :
    x ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k - 1) * (y ^ (2 * k) + L ^ (2 * k) / s ^ k) := by
  have h₁ : (x - y) ^ (2 * k) ≤ L ^ (2 * k) / s ^ k := by
    rw [← (even_two_mul k).pow_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h _).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left ((even_two_mul k).pow_nonneg _) (by positivity)
      (pow_le_pow_right₀ hs (by omega))
  have h₂ := add_pow_two_mul_le (k := k) y (x - y)
  rw [add_sub_cancel] at h₂
  exact h₂.trans (by gcongr)
