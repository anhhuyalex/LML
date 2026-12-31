/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Convex sets and the Hausdorff metric

Rådström's cancellation law says that `A + B ⊆ D + B` implies `A ⊆ closure D` if `D` is convex and
`B` is bounded and nonempty. In particular, a ball contained in a thickening of the same radius of a
convex set `D` has its center in the closure of `D`. So a convex set close to `C` in the Hausdorff
metric contains every point which lies deep enough in `C`. Convexity is preserved by limits in the
Hausdorff metric, so the compact convex subsets of a compact set form a compact space.

## Main results

* `Convex.subset_closure_of_add_subset_closure_add`: Rådström's cancellation law.
* `Convex.mem_closure_of_ball_subset_thickening`: the cancellation of a ball.
* `Convex.compl_thickening_compl_subset_interior`: the points deep in a set with a convex set nearby
  are interior points of the convex set, in finite dimension.
* `TopologicalSpace.NonemptyCompacts.isClosed_setOf_convex`: convexity is a closed condition.
* `TopologicalSpace.NonemptyCompacts.isCompact_setOf_subset_convex`: Blaschke's selection theorem.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.10, for the
  application to uniform laws of large numbers.
-/

public section

open Metric Set
open scoped Pointwise Topology

/-- **Rådström's cancellation law** for sums of sets in a locally convex space: if `D` is convex,
`B` is bounded and nonempty, and `A + B` is contained in the closure of `D + B`, then `A` is
contained in the closure of `D`. -/
theorem Convex.subset_closure_of_add_subset_closure_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {A B D : Set E} (hD : Convex ℝ D) (hB : Bornology.IsVonNBounded ℝ B) (hBne : B.Nonempty)
    (h : A + B ⊆ closure (D + B)) : A ⊆ closure D := by
  intro x hx
  by_contra hxD
  obtain ⟨u, s, hus, hsx⟩ := geometric_hahn_banach_closed_point hD.closure isClosed_closure hxD
  have hbdd : BddAbove (u '' B) :=
    (NormedSpace.isVonNBounded_iff ℝ |>.1 (hB.image u)).bddAbove
  -- a point of `B` at which `u` is almost maximal
  obtain ⟨_, ⟨b, hb, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hBne.image u)
    (sub_lt_self (sSup (u '' B)) (sub_pos.2 hsx))
  have hle : closure (D + B) ⊆ {y | u y ≤ s + sSup (u '' B)} := by
    refine closure_minimal ?_ (isClosed_le u.continuous continuous_const)
    rintro _ ⟨d, hd, b', hb', rfl⟩
    simp only [Set.mem_ofPred_eq, map_add]
    exact add_le_add (hus d (subset_closure hd)).le (le_csSup hbdd (mem_image_of_mem u hb'))
  have h1 : u (x + b) ≤ s + sSup (u '' B) := hle (h (add_mem_add hx hb))
  rw [map_add] at h1
  linarith only [h1, hlt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C D : Set E} {x : E} {δ : ℝ}

/-- **Cancellation of a ball**: if the ball of radius `δ` about `x` is contained in the
`δ`-thickening of a convex set, then `x` belongs to the closure of the set. -/
theorem Convex.mem_closure_of_ball_subset_thickening (hD : Convex ℝ D) (hδ : 0 < δ)
    (h : ball x δ ⊆ Metric.thickening δ D) : x ∈ closure D := by
  refine singleton_subset_iff.1 <| hD.subset_closure_of_add_subset_closure_add
    (NormedSpace.isVonNBounded_ball ℝ E δ) (nonempty_ball.2 hδ) ?_
  rw [singleton_add_ball, add_zero, add_ball_zero]
  exact h.trans subset_closure

/-- **Points deep in a set are interior points of the convex sets nearby**: if `D` is convex and `C`
is contained in its `δ`-thickening, every point at distance at least `2 δ` from the complement of
`C` is an interior point of `D`. -/
theorem Convex.compl_thickening_compl_subset_interior [FiniteDimensional ℝ E] (hD : Convex ℝ D)
    (hδ : 0 < δ) (h : C ⊆ Metric.thickening δ D) :
    (Metric.thickening (2 * δ) Cᶜ)ᶜ ⊆ interior D := by
  intro x hx
  have hball : ball x (2 * δ) ⊆ C := fun y hy => by
    by_contra hyC
    exact hx (mem_thickening_iff.2 ⟨y, hyC, by rwa [dist_comm]⟩)
  have hcl : ball x δ ⊆ closure D := fun y hy =>
    hD.mem_closure_of_ball_subset_thickening hδ <| (ball_subset_ball' <| by
      linarith only [mem_ball.1 hy]).trans (hball.trans h)
  have hxi : x ∈ interior (closure D) :=
    interior_maximal hcl isOpen_ball (mem_ball_self hδ)
  have hne : (interior D).Nonempty := by
    rw [hD.interior_nonempty_iff_affineSpan_eq_top, eq_top_iff,
      ← hD.closure.interior_nonempty_iff_affineSpan_eq_top.1 ⟨x, hxi⟩]
    exact affineSpan_le.2 <| closure_minimal (subset_affineSpan ℝ D)
      (affineSpan ℝ D).isClosed_of_finiteDimensional
  rwa [hD.interior_closure_eq_interior_of_nonempty_interior hne] at hxi

/-- **Convexity is a closed condition** for the Hausdorff metric on nonempty compact sets. -/
theorem TopologicalSpace.NonemptyCompacts.isClosed_setOf_convex :
    IsClosed {K : TopologicalSpace.NonemptyCompacts E | Convex ℝ (K : Set E)} := by
  refine isClosed_of_closure_subset fun K hK => ?_
  rw [Set.mem_ofPred_eq, convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  rw [← K.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨L, hL, hKL⟩ := Metric.mem_closure_iff.1 hK (ε / 2) (half_pos hε)
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hKL
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
    K.isCompact.isBounded L.isCompact.isBounded
  obtain ⟨x', hx', hxx'⟩ := exists_dist_lt_of_hausdorffDist_lt hx hKL hfin
  obtain ⟨y', hy', hyy'⟩ := exists_dist_lt_of_hausdorffDist_lt hy hKL hfin
  obtain ⟨z, hz, hzz⟩ := exists_dist_lt_of_hausdorffDist_lt' (hL hx' hy' ha.le hb.le hab) hKL hfin
  refine ⟨z, hz, ?_⟩
  have h1 : dist (a • x + b • y) (a • x' + b • y') ≤ a * dist x x' + b * dist y y' := by
    refine (dist_add_add_le _ _ _ _).trans_eq ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have h2 := add_lt_add (mul_lt_mul_of_pos_left hxx' ha) (mul_lt_mul_of_pos_left hyy' hb)
  rw [← add_mul, hab, one_mul] at h2
  have h3 := dist_triangle_right (a • x + b • y) z (a • x' + b • y')
  linarith only [h1, h2, h3, hzz]

/-- **Blaschke's selection theorem**: the nonempty compact convex subsets of a compact set form a
compact space in the Hausdorff metric. -/
theorem TopologicalSpace.NonemptyCompacts.isCompact_setOf_subset_convex {K : Set E}
    (hK : IsCompact K) :
    IsCompact {L : TopologicalSpace.NonemptyCompacts E | (L : Set E) ⊆ K ∧ Convex ℝ (L : Set E)} :=
  (isCompact_subsets_of_isCompact hK).inter_right isClosed_setOf_convex
