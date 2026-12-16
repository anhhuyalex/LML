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

/-- **Splitting along an injection:** the coordinates `φ a` and the remaining coordinates of a
vector with independent entries are independent, with the product laws. -/
theorem measurePreserving_pi_comp_prod_compl {α β X : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace X] (μ : β → Measure X) [∀ b, IsProbabilityMeasure (μ b)] {φ : α → β}
    (hφ : Function.Injective φ) [DecidablePred (· ∈ Set.range φ)] :
    MeasurePreserving (fun x : β → X => (fun a => x (φ a), fun b : {b // b ∉ Set.range φ} => x b.1))
      (Measure.pi μ)
      ((Measure.pi fun a => μ (φ a)).prod
        (Measure.pi fun b : {b // b ∉ Set.range φ} => μ b.1)) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd μ (· ∈ Set.range φ)
  have h2 := measurePreserving_pi_comp_injective_of_ne
    (fun b : {b // b ∈ Set.range φ} => μ b.1) (ρ := fun a => ⟨φ a, a, rfl⟩)
    fun _ _ h => hφ (Subtype.ext_iff.1 h)
  exact (h2.prod (MeasurePreserving.id _)).comp h1

end MeasureTheory
