/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Minkowski for second moments from a weighted Young bound

If `x ≤ (1 + θ) A + (1 + θ⁻¹) B` for every `θ > 0` (the output of integrating the pointwise
inequality `(a + b)² ≤ (1 + θ) a² + (1 + θ⁻¹) b²`), then `x ≤ (√A + √B)²`.  This is the
`L²`-triangle inequality `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂` in the form needed for iterated integrals, where
Mathlib's `eLpNorm_add_le` does not apply directly.

* `le_sq_sqrt_add_sqrt_of_forall_pos`: the optimisation over `θ`;
* `le_sqrt_of_forall_pos_le_half_mul_add_inv`: the same for `x ≤ (θ A + θ⁻¹) / 2`, the
  Cauchy–Schwarz bound `E|f| ≤ (E f²)^{1/2}` of a probability measure.
-/

@[expose] public section

/-- **Optimising a weighted Young bound.** If `x ≤ (1 + θ) A + (1 + θ⁻¹) B` for all `θ > 0`, with
`A, B ≥ 0`, then `x ≤ (√A + √B)²`. -/
theorem le_sq_sqrt_add_sqrt_of_forall_pos {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ θ : ℝ, 0 < θ → x ≤ (1 + θ) * A + (1 + θ⁻¹) * B) : x ≤ (√A + √B) ^ 2 := by
  rcases hA.eq_or_lt with rfl | hA'
  · simp only [Real.sqrt_zero, zero_add]
    rw [Real.sq_sqrt hB]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rcases hB.eq_or_lt with rfl | hB'
    · have := h 1 one_pos
      simp only [mul_zero, zero_add] at this ⊢
      linarith
    · have := h (B / ε) (by positivity)
      rw [inv_div] at this
      have e : (1 + ε / B) * B = B + ε := by field_simp
      linarith
  · rcases hB.eq_or_lt with rfl | hB'
    · simp only [Real.sqrt_zero, add_zero]
      rw [Real.sq_sqrt hA]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := h (ε / A) (by positivity)
      have e : (1 + ε / A) * A = A + ε := by field_simp
      simpa [e] using this
    · have hsA := Real.sqrt_pos.2 hA'
      have hsB := Real.sqrt_pos.2 hB'
      have := h (√B / √A) (by positivity)
      have e1 : (1 + √B / √A) * A = A + √A * √B := by
        have : A = √A * √A := (Real.mul_self_sqrt hA).symm
        field_simp
        nlinarith [this]
      have e2 : (1 + (√B / √A)⁻¹) * B = B + √A * √B := by
        have : B = √B * √B := (Real.mul_self_sqrt hB).symm
        rw [inv_div]
        field_simp
        nlinarith [this]
      have e3 : (√A + √B) ^ 2 = A + B + 2 * (√A * √B) := by
        nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
      rw [e1, e2] at this
      linarith

/-- **Optimising a weighted AM-GM bound.** If `x ≤ (θ A + θ⁻¹) / 2` for all `θ > 0`, with
`A ≥ 0`, then `x ≤ √A`.  Integrating the pointwise bound `|f| ≤ (θ f² + θ⁻¹) / 2` against a
probability measure gives `E|f| ≤ (E f²)^{1/2}`, also for iterated integrals. -/
theorem le_sqrt_of_forall_pos_le_half_mul_add_inv {x A : ℝ} (hA : 0 ≤ A)
    (h : ∀ θ : ℝ, 0 < θ → x ≤ (θ * A + θ⁻¹) / 2) : x ≤ √A := by
  rcases hA.eq_or_lt with rfl | hA'
  · simp only [Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := h (1 / (2 * ε)) (by positivity)
    have e : (1 / (2 * ε))⁻¹ = 2 * ε := by rw [one_div, inv_inv]
    rw [e] at this
    linarith
  · have hs := Real.sqrt_pos.2 hA'
    have := h (√A)⁻¹ (inv_pos.2 hs)
    have e1 : (√A)⁻¹ * A = √A := by
      have : A = √A * √A := (Real.mul_self_sqrt hA'.le).symm
      field_simp
      nlinarith [this]
    rw [e1, inv_inv] at this
    linarith
