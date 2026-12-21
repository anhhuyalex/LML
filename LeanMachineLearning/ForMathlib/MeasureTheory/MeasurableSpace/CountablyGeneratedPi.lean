/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Countable products of countably generated measurable spaces

A countable supremum of countably generated σ-algebras is countably generated
(`MeasurableSpace.CountablyGenerated.iSup`). Hence a countable product of countably generated
measurable spaces is countably generated. Mathlib has the binary product instance.

Together with Mathlib's `Lp.SecondCountableTopology`, this makes `Lᵖ(η^{⊗ L})` second countable
for every finite `L` as soon as the σ-algebra of the factor is countably generated.
-/

@[expose] public section

namespace MeasurableSpace


/-- A countable product of countably generated measurable spaces is countably generated. -/
instance CountablyGenerated.pi {ι : Type*} {α : ι → Type*} [Countable ι]
    [∀ i, MeasurableSpace (α i)] [∀ i, CountablyGenerated (α i)] :
    CountablyGenerated (∀ i, α i) :=
  .iSup fun i => .comap fun b : ∀ i, α i => b i

end MeasurableSpace
