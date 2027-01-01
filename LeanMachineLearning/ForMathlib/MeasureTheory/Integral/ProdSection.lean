/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounding a product integral by its sections outside a bad set

## Main results

* `MeasureTheory.integral_prod_le_of_forall_section_le`: if `f ≤ b` everywhere and the integral of
  the section at `y` is at most `a` for `y ∉ B`, then `∫ f ≤ a + b ν(B)`.
-/

public section

namespace MeasureTheory

/-- If `f ≤ b` and the sections of `f` outside the measurable set `B` integrate to at most `a ≥ 0`,
then `∫ f ∂(μ.prod ν) ≤ a + b ν(B)` for probability measures `μ` and `ν`. -/
theorem integral_prod_le_of_forall_section_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) {B : Set β} (hB : MeasurableSet B) {a b : ℝ}
    (ha : 0 ≤ a) (h1 : ∀ x y, f (x, y) ≤ b) (h2 : ∀ y ∉ B, ∫ x, f (x, y) ∂μ ≤ a) :
    ∫ z, f z ∂(μ.prod ν) ≤ a + b * ν.real B := by
  rw [integral_prod_symm f hf]
  have hI : Integrable (fun y => b * B.indicator (1 : β → ℝ) y) ν :=
    (IntegrableOn.integrable_indicator (integrable_const (1 : ℝ)).integrableOn hB).const_mul b
  have hR : Integrable (fun y => a + b * B.indicator (1 : β → ℝ) y) ν := (integrable_const a).add hI
  refine (integral_mono_ae hf.integral_prod_right hR ?_).trans_eq ?_
  · filter_upwards [hf.prod_left_ae] with y hy
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB, Pi.one_apply, mul_one]
      refine (integral_mono hy (integrable_const b) fun x => h1 x y).trans ?_
      exact le_of_eq_of_le (by simp) (le_add_of_nonneg_left ha : b ≤ a + b)
    · simpa [Set.indicator_of_notMem hyB] using h2 y hyB
  · rw [integral_add (integrable_const a) hI, integral_const_mul, integral_indicator_one hB]
    simp

end MeasureTheory

end
