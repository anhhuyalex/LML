/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst

/-!
# A function on one side of its mean is constant

For a probability measure, a real function that is almost everywhere at least its mean is almost
everywhere equal to its mean. The same holds for a function that is at most its mean.
-/

public section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}

/-- A function that is almost everywhere at least its mean is almost everywhere equal to it. -/
theorem ae_eq_integral_of_ae_integral_le (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, ∫ y, f y ∂μ ≤ f x) :
    ∀ᵐ x ∂μ, f x = ∫ y, f y ∂μ := by
  have h0 : ∫ x, (f x - ∫ y, f y ∂μ) ∂μ = 0 := by
    rw [integral_sub_const_of_isProbabilityMeasure μ f _ hf, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (h.mono fun x hx => sub_nonneg.2 hx)
    (hf.sub (integrable_const _))).1 h0] with x hx
  exact sub_eq_zero.1 hx

/-- A function that is almost everywhere at most its mean is almost everywhere equal to it. -/
theorem ae_eq_integral_of_ae_le_integral (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ≤ ∫ y, f y ∂μ) :
    ∀ᵐ x ∂μ, f x = ∫ y, f y ∂μ := by
  have h' := ae_eq_integral_of_ae_integral_le (f := fun x => -f x) hf.neg
    (h.mono fun x hx => by simpa only [integral_neg] using neg_le_neg hx)
  exact h'.mono fun x hx => neg_injective (by simpa only [integral_neg] using hx)

end MeasureTheory
