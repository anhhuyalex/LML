/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Functions of a random variable with finitely many values

If `Z : Ω → γ` is a.e. measurable and `γ` is finite with measurable singletons, every function
`F (Z ω)` is integrable against a finite measure, and a pointwise bound `|F z - c| ≤ B z` on `γ`
passes to expectations: `|E F(Z) - c| ≤ E B(Z)` for a probability measure. This is the step from a
bound at fixed disorder to its disorder average when the disorder takes finitely many values
(for instance a finite array of signs).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω γ E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace γ] [Finite γ]
  [MeasurableSingletonClass γ] {Z : Ω → γ}

/-- Any function of an a.e. measurable variable with finitely many values is integrable against a
finite measure. -/
theorem integrable_comp_of_finite [IsFiniteMeasure P] [NormedAddCommGroup E] (hZ : AEMeasurable Z P)
    (F : γ → E) : Integrable (fun ω => F (Z ω)) P :=
  (Integrable.of_finite (μ := P.map Z) (f := F)).comp_aemeasurable hZ

/-- A pointwise bound `|F z - c| ≤ B z` on the finite value set of `Z` gives
`|E F(Z) - c| ≤ E B(Z)` for a probability measure. -/
theorem abs_integral_comp_sub_le_integral_comp [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    {F B : γ → ℝ} {c : ℝ} (h : ∀ z, |F z - c| ≤ B z) :
    |∫ ω, F (Z ω) ∂P - c| ≤ ∫ ω, B (Z ω) ∂P := by
  have hF := integrable_comp_of_finite hZ F
  have hc : ∫ ω, F (Z ω) ∂P - c = ∫ ω, (F (Z ω) - c) ∂P := by
    rw [integral_sub hF (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [hc]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (hF.sub (integrable_const c)).abs (integrable_comp_of_finite hZ B)
      fun ω => h (Z ω))

end MeasureTheory
