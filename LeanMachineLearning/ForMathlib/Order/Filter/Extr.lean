/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The image of a set at a maximizer

`IsMaxOn.isGreatest_image` is the image form of `IsMaxOn.isLUB`; it gives
`sSup (f '' s) = f a` through `IsGreatest.csSup_eq`.
-/

@[expose] public section

/-- At a maximizer `a ∈ s`, the value `f a` is the greatest element of `f '' s`. -/
theorem IsMaxOn.isGreatest_image {α β : Type*} [Preorder β] {f : α → β} {s : Set α} {a : α}
    (h : IsMaxOn f s a) (ha : a ∈ s) : IsGreatest (f '' s) (f a) :=
  ⟨Set.mem_image_of_mem f ha, Set.forall_mem_image.2 fun _ hx => h hx⟩
