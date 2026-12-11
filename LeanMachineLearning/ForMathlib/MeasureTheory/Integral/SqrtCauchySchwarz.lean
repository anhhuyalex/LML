/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz

/-!
# Cauchy-Schwarz for square roots of bounded nonnegative functions

When a pointwise bound `|D x| ≤ A √(a x) √(b x) + B √(a x)` holds in a parameter `x`, with
`a, b ≥ 0` bounded and measurable, averaging over a probability measure gives the same bound with
`√(∫ a)` and `√(∫ b)`.

## Main declarations

* `MeasureTheory.integral_sqrt_mul_sqrt_le`: `∫ √a √b ≤ √(∫ a) √(∫ b)`.
* `MeasureTheory.integral_sqrt_le_sqrt_integral`: `∫ √a ≤ √(∫ a)`.
* `MeasureTheory.abs_integral_le_of_abs_le_sqrt_mul_sqrt`: the averaged bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Cauchy-Schwarz for square roots of bounded nonnegative functions.** -/
theorem integral_sqrt_mul_sqrt_le {a b : α → ℝ} {C : ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (haC : ∀ x, a x ≤ C) (hbC : ∀ x, b x ≤ C) :
    ∫ x, √(a x) * √(b x) ∂μ ≤ √(∫ x, a x ∂μ) * √(∫ x, b x ∂μ) := by
  have hsa : MemLp (fun x => √(a x)) 2 μ :=
    MemLp.of_bound (ha.sqrt.aestronglyMeasurable) (√C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (haC x))
  have hsb : MemLp (fun x => √(b x)) 2 μ :=
    MemLp.of_bound (hb.sqrt.aestronglyMeasurable) (√C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hbC x))
  have h := abs_integral_mul_le_of_integral_sq_le hsa hsb (Real.sqrt_nonneg (∫ x, a x ∂μ))
    (Real.sqrt_nonneg (∫ x, b x ∂μ))
    (by
      simp only [Real.sq_sqrt (ha0 _)]
      rw [Real.sq_sqrt (integral_nonneg ha0)])
    (by
      simp only [Real.sq_sqrt (hb0 _)]
      rw [Real.sq_sqrt (integral_nonneg hb0)])
  exact (le_abs_self _).trans h

/-- **First absolute moment by Cauchy-Schwarz** for a bounded nonnegative function on a
probability space: `∫ √a ≤ √(∫ a)`. -/
theorem integral_sqrt_le_sqrt_integral {a : α → ℝ} {C : ℝ} (ha : Measurable a)
    (ha0 : ∀ x, 0 ≤ a x) (haC : ∀ x, a x ≤ C) :
    ∫ x, √(a x) ∂μ ≤ √(∫ x, a x ∂μ) := by
  have h := integral_sqrt_mul_sqrt_le (μ := μ) (C := max C 1) ha measurable_const ha0
    (fun _ => zero_le_one) (fun x => (haC x).trans (le_max_left _ _)) fun _ => le_max_right _ _
  simpa using h

/-- **Averaging a pointwise bound of the form `A √a √b + B √a`.** If `|D x| ≤ A √(a x) √(b x) +
B √(a x)` pointwise, with `a, b` bounded nonnegative measurable, then
`|∫ D| ≤ A √(∫ a) √(∫ b) + B √(∫ a)`. -/
theorem abs_integral_le_of_abs_le_sqrt_mul_sqrt {D a b : α → ℝ} {A B C : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (ha : Measurable a) (hb : Measurable b) (ha0 : ∀ x, 0 ≤ a x)
    (hb0 : ∀ x, 0 ≤ b x) (haC : ∀ x, a x ≤ C) (hbC : ∀ x, b x ≤ C)
    (h : ∀ x, |D x| ≤ A * √(a x) * √(b x) + B * √(a x)) :
    |∫ x, D x ∂μ| ≤ A * √(∫ x, a x ∂μ) * √(∫ x, b x ∂μ) + B * √(∫ x, a x ∂μ) := by
  by_cases hD : Integrable D μ
  swap
  · rw [integral_undef hD, abs_zero]
    positivity
  have hsa : Measurable fun x => √(a x) := ha.sqrt
  have hsb : Measurable fun x => √(b x) := hb.sqrt
  have hbd : ∀ (c : α → ℝ), Measurable c → (∀ x, 0 ≤ c x) → (∀ x, c x ≤ C) →
      Integrable (fun x => √(c x)) μ := fun c hc h0 hCc =>
    Integrable.of_bound hc.sqrt.aestronglyMeasurable (√C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hCc x))
  have hi1 : Integrable (fun x => √(a x) * √(b x)) μ :=
    Integrable.of_bound (hsa.mul hsb).aestronglyMeasurable (√C * √C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact mul_le_mul (Real.sqrt_le_sqrt (haC x)) (Real.sqrt_le_sqrt (hbC x))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hi2 := hbd a ha ha0 haC
  have hle : ∫ x, |D x| ∂μ ≤ ∫ x, (A * (√(a x) * √(b x)) + B * √(a x)) ∂μ :=
    integral_mono hD.abs ((hi1.const_mul A).add (hi2.const_mul B)) fun x => by
      have := h x
      linarith
  rw [integral_add (hi1.const_mul A) (hi2.const_mul B), integral_const_mul,
    integral_const_mul] at hle
  have c1 := integral_sqrt_mul_sqrt_le (μ := μ) ha hb ha0 hb0 haC hbC
  have c2 := integral_sqrt_le_sqrt_integral (μ := μ) ha ha0 haC
  calc |∫ x, D x ∂μ| ≤ ∫ x, |D x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := hle
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left c1 hA
      have := mul_le_mul_of_nonneg_left c2 hB
      linarith

end MeasureTheory
