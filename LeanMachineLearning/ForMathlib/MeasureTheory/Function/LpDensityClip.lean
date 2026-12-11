/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity

/-!
# Clipping a class of `L¹(η)` to a probability density

`MeasureTheory.clipDensity` is a measurable retraction of `L¹(η)` onto the closed set of
probability densities: it is the identity on densities and sends all other classes to a fixed
density. Composing a function of densities with it makes the function total, without changing its
values on measures concentrated on the densities.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] (η : Measure α) [IsProbabilityMeasure η]

open scoped Classical in
/-- **A retraction of `L¹(η)` onto the probability densities.** It is the identity on the set of
probability densities (`clipDensity_of_mem`) and sends every other class to a fixed density. It is
measurable (`measurable_clipDensity`), so it makes functions of densities total without changing
their laws on measures concentrated on the densities. -/
noncomputable def clipDensity (f : Lp ℝ 1 η) : Lp ℝ 1 η :=
  if 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1 then f
  else (exists_ae_nonneg_integral_eq_one (η := η)).choose

/-- The clipped class is a probability density. -/
theorem clipDensity_mem (f : Lp ℝ 1 η) :
    0 ≤ᵐ[η] clipDensity η f ∧ ∫ x, clipDensity η f x ∂η = 1 := by
  by_cases h : 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1
  · simp only [clipDensity, h, and_self, ↓reduceIte]
  · simpa only [clipDensity, h, ↓reduceIte] using
      (exists_ae_nonneg_integral_eq_one (η := η)).choose_spec

variable {η}

/-- A probability density is its own clip. -/
theorem clipDensity_of_mem {f : Lp ℝ 1 η} (h : 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1) :
    clipDensity η f = f := by
  simp only [clipDensity, h, and_self, ↓reduceIte]

/-- Clipping is measurable. -/
theorem measurable_clipDensity [MeasurableSpace (Lp ℝ 1 η)] [OpensMeasurableSpace (Lp ℝ 1 η)] :
    Measurable (clipDensity η) := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  classical
  exact Measurable.ite hCm measurable_id measurable_const

end MeasureTheory
