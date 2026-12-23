/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function

/-!
# Finite sums of convex and concave functions

`ConvexOn.sum` and `ConcaveOn.sum`: a finite sum, over a `Finset` of indices, of convex (concave)
functions on a convex set is convex (concave) (induction on the finset from `ConvexOn.add` and
the zero function). Mathlib has the binary `ConvexOn.add` and Jensen's inequality for finite sums
(`ConvexOn.map_sum_le`) but no statement for a sum of functions. The scalars `𝕜` need only be an
ordered semiring and the codomain an ordered additive commutative monoid with a distributive
action (the same classes as `ConvexOn.add`): no module structure, no group structure.
-/

@[expose] public section

variable {𝕜 E β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [DistribMulAction 𝕜 β] {s : Set E}

/-- A finite sum of convex functions on a convex set is convex. This is more general than
`TauCeti.convexOn_sum`: the action on the codomain is a `DistribMulAction`, not a `Module`. -/
theorem ConvexOn.sum (hs : Convex 𝕜 s) {f : ι → E → β} (t : Finset ι)
    (hf : ∀ i ∈ t, ConvexOn 𝕜 s (f i)) : ConvexOn 𝕜 s fun x => ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨hs, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A finite sum of concave functions on a convex set is concave. -/
theorem ConcaveOn.sum (hs : Convex 𝕜 s) {f : ι → E → β} (t : Finset ι)
    (hf : ∀ i ∈ t, ConcaveOn 𝕜 s (f i)) : ConcaveOn 𝕜 s fun x => ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨hs, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
