/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Point masses are characterized by the integrals of bounded continuous functions

A finite measure `μ` that satisfies `∫ f ∂μ = f x` for every bounded continuous real function `f` is
the point mass at `x`.
-/

public section

open scoped BoundedContinuousFunction

namespace MeasureTheory.Measure

/-- A finite measure is the point mass at `x` if and only if it integrates every bounded continuous
real function `f` to `f x`. -/
theorem eq_dirac_iff_forall_integral_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [HasOuterApproxClosed X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {x : X} :
    μ = dirac x ↔ ∀ f : X →ᵇ ℝ, ∫ y, f y ∂μ = f x := by
  have h (f : X →ᵇ ℝ) : ∫ y, f y ∂dirac x = f x :=
    integral_dirac' _ _ f.continuous.stronglyMeasurable
  refine ⟨fun hμ f => hμ ▸ h f, fun hμ => ?_⟩
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => (hμ f).trans (h f).symm

end MeasureTheory.Measure
