/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# A Lipschitz function of a bracketed vector

If every coordinate of `M` lies between the coordinates of `B` and `U`, then `M` is within the sup
distance `max_j (U j - B j)` of `B`, which is at most `∑_j (U j - B j)`.  So a function that is
`K`-Lipschitz for the sup distance changes by at most `K ∑_j (U j - B j)` between `B` and `M`.
-/

public section

open Finset

/-- **A Lipschitz function of a bracketed vector.** If `B j ≤ M j ≤ U j` for every `j` and `Φ` is
`K`-Lipschitz for the sup distance, then `|Φ M - Φ B| ≤ K ∑_j (U j - B j)`. -/
theorem LipschitzWith.abs_sub_le_mul_sum_of_mem_Icc {ι : Type*} [Fintype ι] {Φ : (ι → ℝ) → ℝ}
    {K : NNReal} (hΦ : LipschitzWith K Φ) {M B U : ι → ℝ}
    (hmem : ∀ j, M j ∈ Set.Icc (B j) (U j)) : |Φ M - Φ B| ≤ K * ∑ j, (U j - B j) := by
  have h0 : ∀ j, 0 ≤ U j - B j := fun j => sub_nonneg.2 ((hmem j).1.trans (hmem j).2)
  have hdist : dist M B ≤ ∑ j, (U j - B j) := by
    refine (dist_pi_le_iff (sum_nonneg fun j _ => h0 j)).2 fun j => ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmem j).1)]
    exact (sub_le_sub_right (hmem j).2 _).trans (single_le_sum (fun j _ => h0 j) (mem_univ j))
  rw [← Real.dist_eq]
  exact (hΦ.dist_le_mul M B).trans (mul_le_mul_of_nonneg_left hdist K.2)
