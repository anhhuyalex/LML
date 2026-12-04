/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Two exponential tails are dominated by one

* `Real.exists_mul_exp_neg_div_ge_add`: for `C₁ C₂ ≥ 0` and `θ₁, θ₂ > 0` there
  is `K > 0` with `C₁ exp (-(N θ₁)) + C₂ exp (-(N θ₂)) ≤ K exp (-(N / K))` for every `N ≥ 0`.
-/

@[expose] public section

namespace Real

/-- Two exponential tails `C₁ exp (-N θ₁) + C₂ exp (-N θ₂)` are bounded by `K exp (-N / K)` for one
`K > 0` and all `N ≥ 0`. -/
theorem exists_mul_exp_neg_div_ge_add {C₁ C₂ θ₁ θ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℝ, 0 ≤ N →
      C₁ * Real.exp (-(N * θ₁)) + C₂ * Real.exp (-(N * θ₂)) ≤ K * Real.exp (-(N / K)) := by
  set K : ℝ := max (max (C₁ + C₂) (1 / θ₁)) (1 / θ₂) with hK
  have hK1 : 1 / θ₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK2 : 1 / θ₂ ≤ K := le_max_right _ _
  have hK3 : C₁ + C₂ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK1
  refine ⟨K, hK0, fun N hN => ?_⟩
  have e1 : Real.exp (-(N * θ₁)) ≤ Real.exp (-(N / K)) := Real.exp_le_exp.2 (by
    have : 1 / K ≤ θ₁ := by
      rw [div_le_iff₀ hK0]; rw [div_le_iff₀ hθ₁] at hK1; linarith
    have := mul_le_mul_of_nonneg_left this hN
    rw [mul_one_div] at this; linarith)
  have e2 : Real.exp (-(N * θ₂)) ≤ Real.exp (-(N / K)) := Real.exp_le_exp.2 (by
    have : 1 / K ≤ θ₂ := by
      rw [div_le_iff₀ hK0]; rw [div_le_iff₀ hθ₂] at hK2; linarith
    have := mul_le_mul_of_nonneg_left this hN
    rw [mul_one_div] at this; linarith)
  calc C₁ * Real.exp (-(N * θ₁)) + C₂ * Real.exp (-(N * θ₂))
      ≤ C₁ * Real.exp (-(N / K)) + C₂ * Real.exp (-(N / K)) := by gcongr
    _ = (C₁ + C₂) * Real.exp (-(N / K)) := by ring
    _ ≤ K * Real.exp (-(N / K)) := by gcongr

end Real
