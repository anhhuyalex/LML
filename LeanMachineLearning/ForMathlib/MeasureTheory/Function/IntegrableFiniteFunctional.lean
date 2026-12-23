/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Functionals of at most linear growth of finitely many integrable functions

Let `Ψ` be a measurable functional of the vectors `(h a)` with finitely many entries, and let
`‖Ψ h‖ ≤ c + ∑ a, ‖h a‖`. Examples are `h ↦ log ∑ a, exp (h a)` and the averages of a bounded
observable under the Gibbs measure of the energies `h`. Then `Ψ` of integrable random energies is
integrable.
-/

@[expose] public section

namespace MeasureTheory

/-- A measurable functional of at most linear growth of finitely many integrable functions is
integrable. -/
theorem integrable_comp_of_norm_le_add_sum_norm {Ω α E V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype α] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup V] {Ψ : (α → E) → V} (hΨ : StronglyMeasurable Ψ) {c : ℝ}
    (hΨc : ∀ h, ‖Ψ h‖ ≤ c + ∑ a, ‖h a‖) {X : Ω → α → E} (hX : ∀ a, Integrable (fun ω => X ω a) P) :
    Integrable (fun ω => Ψ (X ω)) P :=
  ((integrable_const c).add (integrable_finsetSum _ fun a _ => (hX a).norm)).mono'
    (hΨ.aestronglyMeasurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun a => (hX a).aestronglyMeasurable.aemeasurable))
    (ae_of_all _ fun ω => hΨc (X ω))

end MeasureTheory
