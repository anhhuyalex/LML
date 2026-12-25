/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz functions of finitely many coordinates

The distance on a finite product is the largest of the distances of the coordinates, so it is at
most their sum. A `K`-Lipschitz function of finitely many coordinates therefore changes by at most
`K` times the sum of the distances of the coordinates (`LipschitzWith.dist_le_mul_sum_dist`).
-/

public section

/-- A `K`-Lipschitz function on a finite product changes by at most `K` times the sum of the
distances of the coordinates. -/
theorem LipschitzWith.dist_le_mul_sum_dist {ι F : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, PseudoMetricSpace (E i)] [PseudoMetricSpace F] {Φ : (∀ i, E i) → F} {K : NNReal}
    (hΦ : LipschitzWith K Φ) (x y : ∀ i, E i) : dist (Φ x) (Φ y) ≤ K * ∑ i, dist (x i) (y i) := by
  refine (hΦ.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  exact (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).2 fun i =>
    Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ i)
