/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Interior points of the unit interval

A point of `(0, 1)` has a closed-off neighbourhood `(δ, 1 - δ)` inside the interval. This is
the radius used to dominate derivatives uniformly near an interior interpolation parameter.
`exists_Ioo_nhds_bound` gives a whole neighbourhood of `t` kept at distance `δ` from `0` and `1`.
`exists_pos_le_one_mul_le` chooses a point of `(0, 1]` at which a linear function is small.
-/

@[expose] public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Given `t ∈ (0, 1)` in a linearly ordered field, there exists an interior radius `δ > 0` such
that `δ < t` and `δ < 1 - t`. -/
theorem exists_pos_lt_of_mem_Ioo {t : K} (ht : t ∈ Set.Ioo (0 : K) 1) :
    ∃ δ : K, 0 < δ ∧ δ < t ∧ δ < 1 - t := by
  obtain ⟨δ, hδ0, hδmin⟩ := exists_between (lt_min ht.1 (sub_pos.2 ht.2))
  exact ⟨δ, hδ0, hδmin.trans_le (min_le_left _ _), hδmin.trans_le (min_le_right _ _)⟩

/-- Given `t ∈ (0, 1)` in a linearly ordered field, there is `δ > 0` such that `(t - δ, t + δ)`
stays at distance at least `δ` from both endpoints `0` and `1` (and in particular lies inside
`(0, 1)`). -/
theorem exists_Ioo_nhds_bound {t : K} (ht : t ∈ Set.Ioo (0 : K) 1) :
    ∃ δ > 0, ∀ t' ∈ Set.Ioo (t - δ) (t + δ), δ ≤ t' ∧ δ ≤ 1 - t' := by
  refine ⟨min (t / 2) ((1 - t) / 2), lt_min (half_pos ht.1) (half_pos (sub_pos.2 ht.2)),
    fun t' ht' => ?_⟩
  have h1 : min (t / 2) ((1 - t) / 2) ≤ t / 2 := min_le_left _ _
  have h2 : min (t / 2) ((1 - t) / 2) ≤ (1 - t) / 2 := min_le_right _ _
  exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩

/-- For `0 ≤ A` and `0 < η` there is `δ ∈ (0, 1]` with `A * δ ≤ η`. -/
theorem exists_pos_le_one_mul_le {A η : K} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ δ : K, 0 < δ ∧ δ ≤ 1 ∧ A * δ ≤ η := by
  have hA1 : 0 < A + 1 := by linarith
  refine ⟨min 1 (η / (A + 1)), lt_min one_pos (div_pos hη hA1), min_le_left _ _, ?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hA).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hA1]
  linarith
