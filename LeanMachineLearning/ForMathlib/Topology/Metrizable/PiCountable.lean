/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic

/-!
# Countable products of pseudo-metrizable spaces

Mathlib proves that finite products of pseudo-metrizable spaces are pseudo-metrizable
(`TopologicalSpace.pseudoMetrizableSpace_pi`), and that countable products of completely
pseudo-metrizable spaces are completely pseudo-metrizable. The same proof as in the finite case
gives countable products of pseudo-metrizable spaces: the product uniformity of countably many
countably generated uniformities is countably generated.

## Main declarations

* `TopologicalSpace.pseudoMetrizableSpace_pi_countable`: a countable product of pseudo-metrizable
  spaces is pseudo-metrizable. With it, the arrays `ℕ → ℕ → X` have outer approximations of closed
  sets by bounded continuous functions, so their finite measures are determined by such functions.
-/

@[expose] public section

namespace TopologicalSpace

/-- **A countable product of pseudo-metrizable spaces is pseudo-metrizable.** -/
instance pseudoMetrizableSpace_pi_countable {ι : Type*} [Countable ι] {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, PseudoMetrizableSpace (A i)] :
    PseudoMetrizableSpace (∀ i, A i) :=
  let := fun i => pseudoMetrizableSpaceUniformity (A i)
  have := fun i => pseudoMetrizableSpaceUniformity_countably_generated (A i)
  inferInstance

end TopologicalSpace
