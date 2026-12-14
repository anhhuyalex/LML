/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The integrals of two squares differ by the distance times the sum of the bounds

For two functions `a`, `b` with values in a normed group on a finite measure space with
`‖a - b‖ ≤ Λ`, `‖a‖ ≤ A` and `‖b‖ ≤ B` almost everywhere,
`|∫ ‖a‖² - ∫ ‖b‖²| ≤ Λ (A + B) μ(univ)`, because `‖a‖² - ‖b‖² = (‖a‖ + ‖b‖) (‖a‖ - ‖b‖)` and
`|‖a‖ - ‖b‖| ≤ ‖a - b‖`.  The real case is `a² - b² = (a + b)(a - b)`.

## Main declarations

* `MeasureTheory.abs_integral_norm_sq_sub_integral_norm_sq_le`;
* `MeasureTheory.abs_integral_sq_sub_integral_sq_le`: the real case.
-/

@[expose] public section

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

/-- **The integrals of two squared norms differ by at most the uniform distance times the sum of
the bounds.**  If `‖a‖ ≤ A`, `‖b‖ ≤ B` and `‖a - b‖ ≤ Λ` almost everywhere then
`|∫ ‖a‖² - ∫ ‖b‖²| ≤ Λ (A + B) μ(univ)`. -/
theorem abs_integral_norm_sq_sub_integral_norm_sq_le [IsFiniteMeasure μ] {a b : Ω → E}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) {A B Λ : ℝ}
    (hA : ∀ᵐ z ∂μ, ‖a z‖ ≤ A) (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) (hΛ : ∀ᵐ z ∂μ, ‖a z - b z‖ ≤ Λ) :
    |∫ z, ‖a z‖ ^ 2 ∂μ - ∫ z, ‖b z‖ ^ 2 ∂μ| ≤ Λ * (A + B) * μ.real Set.univ := by
  have hi : ∀ {f : Ω → E} {C : ℝ}, AEStronglyMeasurable f μ → (∀ᵐ z ∂μ, ‖f z‖ ≤ C) →
      Integrable (fun z => ‖f z‖ ^ 2) μ := fun {f C} hf hC =>
    Integrable.of_bound (hf.norm.pow 2) (C ^ 2) (hC.mono fun z hz => by
      rw [Real.norm_eq_abs, abs_pow, abs_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
  rw [← integral_sub (hi ha hA) (hi hb hB)]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => ‖a z‖ ^ 2 - ‖b z‖ ^ 2)
    (C := Λ * (A + B)) (by
      filter_upwards [hA, hB, hΛ] with z hAz hBz hΛz
      have hs : ‖a z‖ + ‖b z‖ ≤ A + B := add_le_add hAz hBz
      rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, mul_comm Λ,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul hs ((abs_norm_sub_norm_le _ _).trans hΛz) (abs_nonneg _)
        ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hs))
  rwa [Real.norm_eq_abs] at h

/-- **The integrals of two squares differ by at most the uniform distance times the sum of the
bounds.**  If `|a| ≤ A`, `|b| ≤ B` and `|a - b| ≤ Λ` almost everywhere then
`|∫ a² - ∫ b²| ≤ Λ (A + B) μ(univ)`. -/
theorem abs_integral_sq_sub_integral_sq_le [IsFiniteMeasure μ] {a b : Ω → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) {A B Λ : ℝ}
    (hA : ∀ᵐ z ∂μ, |a z| ≤ A) (hB : ∀ᵐ z ∂μ, |b z| ≤ B) (hΛ : ∀ᵐ z ∂μ, |a z - b z| ≤ Λ) :
    |∫ z, a z ^ 2 ∂μ - ∫ z, b z ^ 2 ∂μ| ≤ Λ * (A + B) * μ.real Set.univ := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    abs_integral_norm_sq_sub_integral_norm_sq_le ha hb (A := A) (B := B) (Λ := Λ)
      (hA.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
      (hB.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
      (hΛ.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)

end MeasureTheory
