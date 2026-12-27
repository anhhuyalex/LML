/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun

/-!
# Integrals of coordinate products under product measures

Under an infinite product of probability measures (`Measure.infinitePi`), the lower integral of a
product of functions of distinct coordinates is the product of their lower integrals
(`lintegral_prod_infinitePi`). The coordinates are independent, and no integrability hypothesis is
needed for lower integrals. The same holds for Bochner integrals of real or complex functions
(`integral_prod_infinitePi`), also without integrability. The finite case holds for any σ-finite
factors:
`lintegral_fintype_prod_eq_prod`, from Statlib's `ForMathlib/MeasureTheory/Integral/Pi.lean`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace MeasureTheory

open ProbabilityTheory

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The lower integral of a product of functions of distinct coordinates under an infinite product
of probability measures is the product of the lower integrals. -/
theorem lintegral_prod_infinitePi (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {φ : ∀ i, X i → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, ∏ i ∈ s, φ i (x i) ∂Measure.infinitePi μ = ∏ i ∈ s, ∫⁻ y, φ i y ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hφ)
    fun i => (hφ i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval_infinitePi μ i).lintegral_comp (hφ i)

/-- The integral of a product of functions of distinct coordinates under an infinite product of
probability measures is the product of the integrals. No integrability is needed. -/
theorem integral_prod_infinitePi {ι 𝕜 : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [RCLike 𝕜] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (s : Finset ι)
    {φ : ∀ i, X i → 𝕜} (hφ : ∀ i, Measurable (φ i)) :
    ∫ x, ∏ i ∈ s, φ i (x i) ∂Measure.infinitePi μ = ∏ i ∈ s, ∫ y, φ i y ∂μ i := by
  rw [(iIndepFun_infinitePi hφ).integral_finsetProd s fun i _ =>
    ((hφ i).comp (measurable_pi_apply i)).aemeasurable]
  exact prod_congr rfl fun i _ =>
    (measurePreserving_eval_infinitePi μ i).hasLaw.integral_comp (hφ i).aestronglyMeasurable

end MeasureTheory
