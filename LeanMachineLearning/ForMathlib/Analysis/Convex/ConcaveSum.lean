/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function

/-!
# Finite sums of concave functions

`ConcaveOn.sum`: a finite sum of concave functions on a convex set is concave (induction on the
finset from `ConcaveOn.add` and `concaveOn_const`).
-/

@[expose] public section

variable {𝕜 E β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] {s : Set E}

/-- A finite sum of concave functions on a convex set is concave. -/
theorem ConcaveOn.sum (hs : Convex 𝕜 s) {f : ι → E → β} (t : Finset ι)
    (hf : ∀ i ∈ t, ConcaveOn 𝕜 s (f i)) : ConcaveOn 𝕜 s fun x => ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : β) hs
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
