/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi

/-!
# Marginals of a finite product measure along an injection

Restricting `Measure.pi m` along an injective reindexing `f : α → ι` gives the product of the
measures `m ∘ f`. Mathlib has the statement for infinite products,
`MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj`, from which this one is deduced. (The
marginal of an infinite product on finitely many coordinates is
`measurePreserving_restrict_infinitePi` in `ExchangeableMixture.lean`.)
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {ι α T : Type*} [MeasurableSpace T]

/-- **Marginal of a finite product measure along an injection.** -/
theorem map_pi_comp_injective [Fintype ι] [Fintype α] (m : ι → Measure T)
    [∀ i, IsProbabilityMeasure (m i)] {f : α → ι} (hf : Function.Injective f) :
    (Measure.pi m).map (fun ω a => ω (f a)) = Measure.pi fun a : α => m (f a) := by
  rw [← infinitePi_eq_pi, ← infinitePi_eq_pi]
  exact map_infinitePi_infinitePi_of_inj (P := m) hf

end MeasureTheory.Measure
