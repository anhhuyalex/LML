/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals over a one-index product measure

A product measure indexed by a type with a unique element is the measure itself, so the integral of
a function of the single coordinate is the integral against the factor.

* `MeasureTheory.integral_pi_unique`: `∫ x, g (x default) ∂(Measure.pi fun _ => μ) = ∫ a, g a ∂μ`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **One replica:** the integral of a function of the only coordinate of a point of `ι → X`, for a
type `ι` with a unique element, against the product measure `Measure.pi fun _ => μ` is the integral
against `μ`. -/
theorem integral_pi_unique {ι X E : Type*} [Unique ι] [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (g : X → E) :
    ∫ x : ι → X, g (x default) ∂(Measure.pi fun _ : ι => μ) = ∫ a, g a ∂μ :=
  (measurePreserving_funUnique μ ι).integral_comp' (g := g)

end MeasureTheory
