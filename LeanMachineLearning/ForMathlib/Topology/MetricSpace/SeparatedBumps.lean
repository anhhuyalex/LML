/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Bumps at separated centres

In a pseudometric space, the bumps `x ↦ L max(r - d(x, cₖ), 0)` at centres `cₖ` which are at
distance at least `2 r` from each other have disjoint supports, and the sum of any of them is
`L`-Lipschitz.

## Main results

* `Metric.bump_eq_zero_or`: disjoint supports.
* `Metric.lipschitzWith_sum_ite_bump`: the sum of a subfamily is `L`-Lipschitz.
-/

public section

namespace Metric

variable {X ι : Type*} [PseudoMetricSpace X] {c : ι → X} {r L : ℝ}

/-- Bumps at `2 r`-separated centres have disjoint supports. -/
theorem bump_eq_zero_or (hsep : Pairwise fun j k => 2 * r ≤ dist (c j) (c k)) {j k : ι}
    (hjk : j ≠ k) (x : X) :
    L * max (r - dist x (c j)) 0 = 0 ∨ L * max (r - dist x (c k)) 0 = 0 := by
  have h (i : ι) (hi : L * max (r - dist x (c i)) 0 ≠ 0) : dist x (c i) < r := by
    by_contra hc
    exact hi (by rw [max_eq_right (by linarith), mul_zero])
  by_contra hx
  push Not at hx
  linarith [hsep hjk, dist_triangle_left (c j) (c k) x, h j hx.1, h k hx.2]

/-- A sum of bumps of height `L r` at `2 r`-separated centres is `L`-Lipschitz. -/
theorem lipschitzWith_sum_ite_bump [Fintype ι] (hL : 0 ≤ L)
    (hsep : Pairwise fun j k => 2 * r ≤ dist (c j) (c k)) (ω : ι → Bool) :
    LipschitzWith L.toNNReal
      fun x => ∑ k, if ω k then L * max (r - dist x (c k)) 0 else 0 := by
  have hb (k : ι) (x y : X) : L * max (r - dist x (c k)) 0 ≤
      L * max (r - dist y (c k)) 0 + L * dist x y := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) hL
    have := dist_triangle y x (c k)
    rw [dist_comm y x] at this
    linarith [le_max_left (r - dist y (c k)) 0]
  have hnn (x : X) (k : ι) : 0 ≤ if ω k then L * max (r - dist x (c k)) 0 else 0 := by
    split_ifs
    exacts [mul_nonneg hL (le_max_right _ _), le_rfl]
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  rw [Real.coe_toNNReal L hL]
  by_cases hx : ∀ k, (if ω k then L * max (r - dist x (c k)) 0 else 0) = 0
  · rw [Finset.sum_eq_zero fun k _ => hx k]
    exact add_nonneg (Finset.sum_nonneg fun k _ => hnn y k) (by positivity)
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  have hω : ω k = true := by
    by_contra h
    exact hk (ite_eq_right h)
  rw [ite_eq_left hω] at hk
  rw [Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), ite_eq_left hω]
  · refine (hb k x y).trans (add_le_add ?_ le_rfl)
    exact le_of_eq_of_le (ite_eq_left hω).symm
      (Finset.single_le_sum (fun j _ => hnn y j) (Finset.mem_univ k))
  · rw [(bump_eq_zero_or (L := L) hsep hj x).resolve_right hk, ite_self]

end Metric
