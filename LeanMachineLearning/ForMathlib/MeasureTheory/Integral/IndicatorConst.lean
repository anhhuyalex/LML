/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The integral of a function with two values

Let `f` be equal to `x` on `A` and to `y` outside `A`. Then `∫ f = μ A • x + μ Aᶜ • y`. For an
indicator, the integral of `g ∘ A.indicator (fun _ => t)` is `μ Aᶜ • g 0 + μ A • g t`.
-/

public section

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}

/-- The integral of a function with two values. -/
theorem integral_piecewise_const [∀ x, Decidable (x ∈ A)] (hA : MeasurableSet A) (x y : E) :
    ∫ ω, A.piecewise (fun _ => x) (fun _ => y) ω ∂μ = μ.real A • x + μ.real Aᶜ • y := by
  rw [integral_piecewise hA (integrable_const x).integrableOn (integrable_const y).integrableOn,
    setIntegral_const, setIntegral_const]

/-- The integral of a function of an indicator with a constant value. -/
theorem integral_comp_indicator_const {Y : Type*} [Zero Y] (hA : MeasurableSet A) (g : Y → E)
    (t : Y) : ∫ x, g (A.indicator (fun _ => t) x) ∂μ = μ.real Aᶜ • g 0 + μ.real A • g t := by
  classical
  rw [add_comm, ← integral_piecewise_const hA]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

end MeasureTheory
