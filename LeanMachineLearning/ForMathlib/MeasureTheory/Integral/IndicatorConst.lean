/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The integral of a function of an indicator

The function `A.indicator (fun _ => t)` has the two values `0` and `t`. So the integral of
`g ∘ A.indicator (fun _ => t)` is `μ Aᶜ • g 0 + μ A • g t`. The integral of the function that is `t`
at one point and `0` elsewhere is the mass of the point times `t`.
-/

@[expose] public section

namespace MeasureTheory

/-- The integral of a function of an indicator with a constant value. -/
theorem integral_comp_indicator_const {X Y E : Type*} [MeasurableSpace X] [Zero Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (g : Y → E) (t : Y) :
    ∫ x, g (A.indicator (fun _ => t) x) ∂μ = μ.real Aᶜ • g 0 + μ.real A • g t := by
  have h : ∀ x, g (A.indicator (fun _ => t) x) =
      Aᶜ.indicator (fun _ => g 0) x + A.indicator (fun _ => g t) x := fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  simp only [h]
  rw [integral_add ((integrable_const _).indicator hA.compl) ((integrable_const _).indicator hA),
    integral_indicator_const _ hA.compl, integral_indicator_const _ hA]

/-- The integral of a function with the value `t` at one point and `0` elsewhere. -/
theorem integral_ite_eq_smul {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [DecidableEq X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X)
    (c : X) (t : E) : ∫ x, (if x = c then t else 0) ∂μ = μ.real {c} • t := by
  simpa [Set.indicator_apply] using integral_indicator_const (μ := μ) t (measurableSet_singleton c)

end MeasureTheory
