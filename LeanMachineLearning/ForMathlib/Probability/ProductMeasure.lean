/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi

/-!
# Lower integrals of coordinate products under product measures

Under an infinite product of probability measures (`Measure.infinitePi`), the lower integral of a
product of functions of distinct coordinates is the product of their lower integrals
(`lintegral_prod_infinitePi`). The coordinates are independent, and no integrability hypothesis is
needed for lower integrals. The finite case holds for any σ-finite factors:
`lintegral_fintype_prod_eq_prod` in `ForMathlib/MeasureTheory/Integral/Pi.lean`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace MeasureTheory

open ProbabilityTheory

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The integral of a product of functions of distinct coordinates under an infinite product of
probability measures is the product of the integrals. -/
theorem lintegral_prod_infinitePi (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {φ : ∀ i, X i → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, ∏ i ∈ s, φ i (x i) ∂Measure.infinitePi μ = ∏ i ∈ s, ∫⁻ y, φ i y ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hφ)
    fun i => (hφ i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval_infinitePi μ i).lintegral_comp (hφ i)

end MeasureTheory
