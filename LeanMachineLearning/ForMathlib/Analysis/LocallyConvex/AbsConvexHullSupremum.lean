/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Basic.ENNReal.Real

/-!
# The supremum of a seminorm over an absolutely convex hull

* `Seminorm.iSup_ofReal_absConvexHull`: a seminorm has the same supremum over a set and over its
  absolutely convex hull. With `p g = |∑ i, ε i * g (X i)|` this compares the empirical process of a
  class of functions with the one of its symmetric convex hull, with the constant `1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.21.
-/

public section

/-- **A seminorm has the same supremum over a set and over its absolutely convex hull.** -/
theorem Seminorm.iSup_ofReal_absConvexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (s : Set E) :
    ⨆ g ∈ absConvexHull ℝ s, ENNReal.ofReal (p g) = ⨆ f ∈ s, ENNReal.ofReal (p f) := by
  refine le_antisymm (iSup₂_le fun g hg ↦ ?_)
    (iSup₂_le fun f hf ↦ le_iSup₂_of_le f (subset_absConvexHull hf) le_rfl)
  rcases eq_or_ne (⨆ f ∈ s, ENNReal.ofReal (p f)) ⊤ with h | h
  · exact h ▸ le_top
  have hs : s ⊆ p.closedBall 0 (⨆ f ∈ s, ENNReal.ofReal (p f)).toReal := fun f hf ↦ by
    rw [p.mem_closedBall_zero, ← ENNReal.ofReal_le_iff_le_toReal h]
    exact le_iSup₂ (f := fun f _ ↦ ENNReal.ofReal (p f)) f hf
  have h1 := absConvexHull_min hs ⟨p.balanced_closedBall_zero _, p.convex_closedBall _ _⟩ hg
  rwa [p.mem_closedBall_zero, ← ENNReal.ofReal_le_iff_le_toReal h] at h1
