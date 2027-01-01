/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Topology

/-!
# The supremum of a concave function over the interior of its domain

A concave function on a convex set with nonempty interior has the same upper bounds on the interior
as on the whole set. So its supremum does not see the boundary, and no continuity is needed there.

## Main results

* `ConcaveOn.upperBounds_image_interior`.
-/

public section

open Filter Set Topology

/-- **A concave function has the same upper bounds on the interior of its domain as on the domain**,
if the interior is not empty. The function need not be continuous at the boundary. -/
theorem ConcaveOn.upperBounds_image_interior {E β : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommMonoid β]
    [PartialOrder β] [Module ℝ β] [TopologicalSpace β] [ClosedIicTopology β] [ContinuousAdd β]
    [ContinuousSMul ℝ β] {s : Set E} {f : E → β}
    (hf : ConcaveOn ℝ s f) (hs : (interior s).Nonempty) :
    upperBounds (f '' interior s) = upperBounds (f '' s) := by
  refine Subset.antisymm (fun c hc ↦ ?_) (upperBounds_mono_set (image_mono interior_subset))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := hs
  have hlim : Tendsto (fun θ : ℝ ↦ (1 - θ) • f x + θ • f y) (𝓝[>] 0) (𝓝 (f x)) := by
    have h : Continuous fun θ : ℝ ↦ (1 - θ) • f x + θ • f y := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
  refine (hf.2 hx (interior_subset hy) (sub_nonneg.2 hθ.2.le) hθ.1.le (by ring)).trans
    (hc (mem_image_of_mem f ?_))
  exact hf.1.combo_self_interior_mem_interior hx hy (sub_nonneg.2 hθ.2.le) hθ.1 (by ring)
