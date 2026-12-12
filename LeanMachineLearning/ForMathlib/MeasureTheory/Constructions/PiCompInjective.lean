/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective

/-!
# The marginal of a product measure along an injection of the index set

Restricting a vector with law `⊗_{k : R'} μ k` to the coordinates `ρ r` (`ρ` injective) gives the
law `⊗_{r : R} μ (ρ r)`. (For identical coordinate laws this is
`MeasureTheory.measurePreserving_pi_comp_injective`.) The pushforward identity itself is
`MeasureTheory.Measure.map_pi_comp_injective`, proved through `Measure.infinitePi`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Marginal of a product of probability measures along an injection:** restricting a vector with
independent coordinates of laws `μ k` (`k : R'`) to the coordinates `ρ r` (`ρ` injective) gives
independent coordinates of laws `μ (ρ r)`. -/
theorem measurePreserving_pi_comp_injective_of_ne {R R' X : Type*} [Fintype R] [Fintype R']
    [MeasurableSpace X] (μ : R' → Measure X) [∀ k, IsProbabilityMeasure (μ k)] {ρ : R → R'}
    (hρ : Function.Injective ρ) :
    MeasurePreserving (fun (τ : R' → X) (r : R) => τ (ρ r)) (Measure.pi μ)
      (Measure.pi fun r : R => μ (ρ r)) :=
  ⟨by fun_prop, Measure.map_pi_comp_injective μ hρ⟩

end MeasureTheory
