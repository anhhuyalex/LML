/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Order.Bounds.Image

/-!
# Upper bounds for the image of a difference

`BddAbove.image_sub_of_bddBelow`: if `f` is bounded above and `g` is bounded below on `s`, then
`x ↦ f x - g x` is bounded above on `s`. It is the common step behind the boundedness of
Legendre–Fenchel transforms over compact sets (`bddAbove_sub_image_of_isCompact`) and of
`ψ - I` in Varadhan's lemma
(`ProbabilityTheory.bddAbove_sub_of_isCompact_continuousOn_lowerSemicontinuousOn`).
-/

@[expose] public section

/-- If `f` is bounded above and `g` is bounded below on `s`, then `f - g` is bounded above
on `s`. -/
theorem BddAbove.image_sub_of_bddBelow {α β : Type*} [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {f g : α → β} {s : Set α} (hf : BddAbove (f '' s))
    (hg : BddBelow (g '' s)) : BddAbove ((fun x => f x - g x) '' s) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨M - m, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact sub_le_sub (hM ⟨x, hx, rfl⟩) (hm ⟨x, hx, rfl⟩)
