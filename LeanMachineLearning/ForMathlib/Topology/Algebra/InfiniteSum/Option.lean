/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sums over an index type with one additional element

## Main results

* `HasSum.option`: if `∑ᵢ f (some i) = s`, then the sum of `f` over `Option ι` is `f none + s`.
-/

public section

/-- A sum over `Option ι` is the term at `none` plus the sum over `ι`. -/
theorem HasSum.option {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {f : Option ι → M} {s : M} (h : HasSum (fun i ↦ f (some i)) s) : HasSum f (f none + s) := by
  refine (?_ : HasSum (f ∘ ((↑) : ({none} : Set (Option ι)) → Option ι)) (f none)).add_isCompl
    (Set.isCompl_range_some_none ι).symm ((Option.some_injective ι).hasSum_range_iff.2 h)
  exact hasSum_unique (f ∘ ((↑) : ({none} : Set (Option ι)) → Option ι))
