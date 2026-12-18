/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function

/-!
# The sign of a strictly concave function beyond a root

A strictly concave function which is nonnegative at one point and nonpositive at a second one is
negative beyond the second point. This is the argument behind the uniqueness of the positive
solution of a fixed point equation `m = f m` with `f` strictly concave and `f 0 ≥ 0`. The
positivity between the two points is `StrictConcaveOn.lt_on_openSegment`.

## Main declarations

* `StrictConcaveOn.neg_of_mem_openSegment`
-/

@[expose] public section

/-- Let `f` be strictly concave on `s`, with `0 ≤ f x` and `f y ≤ 0` for a point `y` strictly
between `x` and `z ≠ x`. Then `f z < 0`. -/
theorem StrictConcaveOn.neg_of_mem_openSegment {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    [Module 𝕜 β] [PosSMulStrictMono 𝕜 β] {s : Set E} {f : E → β} (hf : StrictConcaveOn 𝕜 s f)
    {x y z : E} (hx : x ∈ s) (hz : z ∈ s) (hxz : x ≠ z) (hy : y ∈ openSegment 𝕜 x z)
    (hfx : 0 ≤ f x) (hfy : f y ≤ 0) : f z < 0 := by
  by_contra h
  exact (hfy.trans (le_min hfx (not_lt.1 h))).not_gt (hf.lt_on_openSegment hx hz hxz hy)
