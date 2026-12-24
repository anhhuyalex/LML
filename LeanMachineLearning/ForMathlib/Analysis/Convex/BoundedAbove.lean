/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import TauCeti.Analysis.Convex.BddAbove

/-!
# Convex functions that are bounded above

A convex function on a whole vector space is constant if it is bounded above
(`ConvexOn.eq_of_bddAbove`, from Tau Ceti). So a continuous convex
function with compact support on a noncompact space is zero.

## Main results

* `ConvexOn.eq_zero_of_hasCompactSupport`: a convex function with compact support is zero.
-/

public section

open Set

/-- **A continuous convex function with compact support is zero,** on a noncompact space. -/
theorem ConvexOn.eq_zero_of_hasCompactSupport {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [NoncompactSpace E] {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    (hc : Continuous f) (hfc : HasCompactSupport f) : f = 0 := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hc
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hfc.isCompact.ne_univ
  have hbdd : BddAbove (range f) := ⟨B, forall_mem_range.2 fun x => (le_abs_self _).trans (hB x)⟩
  exact funext fun x => (hf.eq_of_bddAbove hbdd x y).trans (image_eq_zero_of_notMem_tsupport hy)
