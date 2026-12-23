/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.FiniteCommonBound
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# A common bound for finitely many continuous functions with compact support

A continuous function with compact support is bounded
(`HasCompactSupport.exists_bound_of_continuous`). Finitely many of them have a common bound.

## Main declarations

* `HasCompactSupport.exists_forall_norm_le`: the common bound.
-/

@[expose] public section

/-- Finitely many continuous functions with compact support have a common bound. -/
@[to_additive /-- Finitely many continuous functions with compact support have a common bound. -/]
theorem HasCompactMulSupport.exists_forall_norm_le {Θ X E : Type*} [Finite Θ] [TopologicalSpace X]
    [SeminormedGroup E] {f : Θ → X → E} (hfc : ∀ θ, HasCompactMulSupport (f θ))
    (hf : ∀ θ, Continuous (f θ)) : ∃ C, ∀ θ x, ‖f θ x‖ ≤ C :=
  Finite.exists_forall_forall_le fun θ => (hfc θ).exists_bound_of_continuous (hf θ)
