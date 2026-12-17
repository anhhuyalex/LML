/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Probability.Kernel.Representation

/-!
# Transition functions with a density as images of a uniform variable

A Markov kernel to a standard Borel space is the image of the uniform law on `[0, 1]` under a
measurable function (`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval` in Mathlib).
This file applies this to a transition function that is changed by a density.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace ProbabilityTheory

/-- **A change of density of a transition function, as the image of a uniform variable.** Let
`a ↦ τ.map (F a)` be a transition function to a standard Borel space, given as the image of a
measure `τ`. Change the law of the variable by a density `W a` of total mass one. The new
transition function is the image of the uniform law on `[0, 1]` under a function `F' a` that depends
on `a` in a measurable way. -/
theorem exists_measurable_map_withDensity_eq {A T X : Type*} [MeasurableSpace A]
    [MeasurableSpace T] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] {τ : Measure T}
    [SFinite τ] {W : A → T → ℝ≥0∞} (hW : Measurable (uncurry W)) (hW1 : ∀ a, ∫⁻ t, W a t ∂τ = 1)
    {F : A → T → X} (hF : Measurable (uncurry F)) :
    ∃ F' : A → unitInterval → X, Measurable (uncurry F') ∧
      ∀ a, (τ.withDensity (W a)).map (F a) = (volume : Measure unitInterval).map (F' a) := by
  have hp : ∀ a, IsProbabilityMeasure ((τ.withDensity (W a)).map (F a)) := fun a => by
    have : IsProbabilityMeasure (τ.withDensity (W a)) := ⟨by simpa using hW1 a⟩
    exact (Measure.isProbabilityMeasure_map_iff hF.of_uncurry_left.aemeasurable).2 inferInstance
  let κ : Kernel A X := ⟨fun a => (τ.withDensity (W a)).map (F a),
    Measure.measurable_of_measurable_coe _ fun s hs => by
      have : ∀ a, (τ.withDensity (W a)).map (F a) s =
          ∫⁻ t, (uncurry F ⁻¹' s).indicator (uncurry W) (a, t) ∂τ := fun a => by
        rw [Measure.map_apply hF.of_uncurry_left hs,
          withDensity_apply _ (hF.of_uncurry_left hs), ← lintegral_indicator
            (hF.of_uncurry_left hs)]
        rfl
      simp only [this]
      exact (hW.indicator (hF hs)).lintegral_prod_right'⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  obtain ⟨F', hF', h⟩ := κ.exists_measurable_map_eq_unitInterval
  exact ⟨F', hF', fun a => (h a).symm⟩

end ProbabilityTheory
