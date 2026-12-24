/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope

/-!
# Supporting slopes of a convex function with bounded increments

A convex function on an interval `[a, b]` has a supporting line at every interior point. If its
increments are between `0` and `K * (y - x)`, then there is one at the two end points as well, and
all slopes can be chosen in `[0, K]`.
-/

@[expose] public section

open Set

/-- **Supporting lines with bounded slopes, up to the end points.** If `f` is convex on `[a, b]` and
`0 ≤ f y - f x ≤ K * (y - x)` for `x ≤ y`, then `f` has a supporting line with a slope in `[0, K]`
at every point of `[a, b]`. -/
theorem ConvexOn.exists_supporting_slope_mem_Icc {f : ℝ → ℝ} {a b K : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hK : 0 ≤ K) (hmono : MonotoneOn f (Icc a b))
    (hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f y - f x ≤ K * (y - x)) {x : ℝ}
    (hx : x ∈ Icc a b) : ∃ s ∈ Icc 0 K, ∀ y ∈ Icc a b, f x + s * (y - x) ≤ f y := by
  set S := insert 0 ((fun z => (f x - f z) / (x - z)) '' Ico a x) with hS
  have hmem {z : ℝ} (hz : z ∈ Ico a x) : z ∈ Icc a b := ⟨hz.1, hz.2.le.trans hx.2⟩
  have hub : ∀ s ∈ S, s ≤ K := by
    refine forall_mem_insert.2 ⟨hK, forall_mem_image.2 fun z hz => ?_⟩
    exact (div_le_iff₀ (sub_pos.2 hz.2)).2 (hle z (hmem hz) x hx hz.2.le)
  have hbdd : BddAbove S := ⟨K, hub⟩
  refine ⟨sSup S, ⟨le_csSup hbdd (mem_insert _ _), csSup_le (insert_nonempty _ _) hub⟩,
    fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | rfl | h
  · have h1 := le_csSup hbdd (mem_insert_of_mem 0 (mem_image_of_mem _ (⟨hy.1, h⟩ : y ∈ Ico a x)))
    rw [div_le_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 : sSup S ≤ (f y - f x) / (y - x) := by
      refine csSup_le (insert_nonempty _ _) (forall_mem_insert.2 ⟨div_nonneg
        (sub_nonneg.2 (hmono hx hy h.le)) (sub_nonneg.2 h.le), forall_mem_image.2 fun z hz => ?_⟩)
      exact hf.slope_mono_adjacent (hmem hz) hy hz.2 h
    rw [le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
