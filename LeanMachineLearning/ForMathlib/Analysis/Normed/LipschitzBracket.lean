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
`K`-Lipschitz for the sup distance changes by at most `K ∑_j (U j - B j)` between `B` and `M`
(`LipschitzWith.abs_sub_le_mul_sum_of_mem_Icc`).  If the bracket fails on a few coordinates, a
bounded Lipschitz function pays in addition a constant for each of them
(`LipschitzWith.abs_sub_le_mul_sum_add_mul_sum_ite`).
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
  exact (hΦ.dist_le_mul M B).trans (mul_le_mul_of_nonneg_left hdist K.val_nonneg)

/-- **A Lipschitz function of a vector bracketed off a few coordinates.**  Let `|Φ| ≤ C` be
`K`-Lipschitz, `U j - B j ≥ -w` with `w ≥ 0`, and `B j ≤ M j ≤ U j` except for the `bad` `j`.  Then
`|Φ M - Φ B| ≤ K ∑_j (U j - B j) + (2 C + K |ι| w) #bad`. -/
theorem LipschitzWith.abs_sub_le_mul_sum_add_mul_sum_ite {ι : Type*} [Fintype ι]
    {Φ : (ι → ℝ) → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ) {C w : ℝ} (hC : ∀ y, |Φ y| ≤ C)
    (hw0 : 0 ≤ w) {M B U : ι → ℝ} (hw : ∀ j, -w ≤ U j - B j) (bad : ι → Prop) [DecidablePred bad]
    (hmem : ∀ j, ¬ bad j → M j ∈ Set.Icc (B j) (U j)) :
    |Φ M - Φ B| ≤ K * ∑ j, (U j - B j) +
      (2 * C + K * (Fintype.card ι * w)) * ∑ j, if bad j then 1 else 0 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ 2 * C + K * (Fintype.card ι * w) := by positivity
  have hind (j : ι) : (0 : ℝ) ≤ if bad j then 1 else 0 := by split_ifs <;> norm_num
  by_cases hgood : ∀ j, ¬ bad j
  · exact (hΦ.abs_sub_le_mul_sum_of_mem_Icc fun j => hmem j (hgood j)).trans
      (le_add_of_nonneg_right (mul_nonneg hD0 (sum_nonneg fun j _ => hind j)))
  obtain ⟨j, hj⟩ := not_forall_not.1 hgood
  have h1 : (1 : ℝ) ≤ ∑ j, if bad j then 1 else 0 := by
    refine le_trans ?_ (single_le_sum (fun j _ => hind j) (mem_univ j))
    rw [ite_eq_left hj]
  have h2 : -(Fintype.card ι * w) ≤ ∑ j, (U j - B j) :=
    le_trans (by simp) (sum_le_sum fun j (_ : j ∈ univ) => hw j)
  calc |Φ M - Φ B| ≤ C + C := (abs_sub _ _).trans (add_le_add (hC _) (hC _))
    _ = K * -(Fintype.card ι * w) + (2 * C + K * (Fintype.card ι * w)) * 1 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h2 K.val_nonneg)
        (mul_le_mul_of_nonneg_left h1 hD0)
