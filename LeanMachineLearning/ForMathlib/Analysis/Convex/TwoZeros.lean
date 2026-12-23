/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The two zeros of a convex function of one variable

## Main results

* `ConvexOn.exists_two_zeros`: a continuous convex function on `[u, v]` that is positive at `u` and
  at `v` and negative somewhere has exactly two zeros, and it is negative exactly between them.
-/

public section

open Set

/-- **A continuous convex function that is positive at both endpoints and negative somewhere** has
exactly two zeros `x₁ < x₂` in `[u, v]`. They are inside `(u, v)`, on both sides of every point
where the function is negative, and the function is negative exactly on `(x₁, x₂)`. -/
theorem ConvexOn.exists_two_zeros {f : ℝ → ℝ} {u v c : ℝ} (hf : ConvexOn ℝ (Icc u v) f)
    (hfc : ContinuousOn f (Icc u v)) (hc : c ∈ Icc u v) (hu : 0 < f u) (hv : 0 < f v)
    (hc0 : f c < 0) :
    ∃ x₁ x₂ : ℝ, u < x₁ ∧ x₁ < c ∧ c < x₂ ∧ x₂ < v ∧ ∀ x ∈ Icc u v,
      (f x < 0 ↔ x ∈ Ioo x₁ x₂) ∧ (f x = 0 ↔ x = x₁ ∨ x = x₂) := by
  obtain ⟨x₁, hx₁, h1⟩ := intermediate_value_Icc' hc.1 (hfc.mono (Icc_subset_Icc_right hc.2))
    ⟨hc0.le, hu.le⟩
  obtain ⟨x₂, hx₂, h2⟩ := intermediate_value_Icc hc.2 (hfc.mono (Icc_subset_Icc_left hc.1))
    ⟨hc0.le, hv.le⟩
  have hux₁ : u < x₁ := hx₁.1.lt_of_ne fun h => hu.ne' (h ▸ h1)
  have hx₁c : x₁ < c := hx₁.2.lt_of_ne fun h => hc0.ne (h ▸ h1)
  have hcx₂ : c < x₂ := hx₂.1.lt_of_ne fun h => hc0.ne (h ▸ h2)
  have hx₂v : x₂ < v := hx₂.2.lt_of_ne fun h => hv.ne' (h ▸ h2)
  -- inside `(x₁, x₂)` the function is negative, and outside `[x₁, x₂]` it is positive
  have hin (x : ℝ) (hx : x ∈ Ioo x₁ x₂) : f x < 0 := by
    rcases lt_trichotomy x c with h | rfl | h
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ : x ∈ openSegment ℝ x₁ c := by
        rw [openSegment_eq_Ioo hx₁c]; exact ⟨hx.1, h⟩
      have h3 := hf.2 ⟨hx₁.1, hx₁.2.trans hc.2⟩ hc ha.le hb.le hab
      simp only [smul_eq_mul, h1, mul_zero, zero_add] at h3 ⊢
      exact h3.trans_lt (mul_neg_of_pos_of_neg hb hc0)
    · exact hc0
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ : x ∈ openSegment ℝ c x₂ := by
        rw [openSegment_eq_Ioo hcx₂]; exact ⟨h, hx.2⟩
      have h3 := hf.2 hc ⟨hc.1.trans hx₂.1, hx₂.2⟩ ha.le hb.le hab
      simp only [smul_eq_mul, h2, mul_zero, add_zero] at h3 ⊢
      exact h3.trans_lt (mul_neg_of_pos_of_neg ha hc0)
  have hleft (x : ℝ) (hx : x ∈ Icc u v) (h : x < x₁) : 0 < f x := by
    by_contra! h3
    obtain ⟨a, b, ha, hb, hab, h5⟩ : x₁ ∈ openSegment ℝ x c := by
      rw [openSegment_eq_Ioo (h.trans hx₁c)]; exact ⟨h, hx₁c⟩
    have h4 := hf.2 hx hc ha.le hb.le hab
    rw [h5, h1, smul_eq_mul, smul_eq_mul] at h4
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h3, mul_neg_of_pos_of_neg hb hc0]
  have hright (x : ℝ) (hx : x ∈ Icc u v) (h : x₂ < x) : 0 < f x := by
    by_contra! h3
    obtain ⟨a, b, ha, hb, hab, h5⟩ : x₂ ∈ openSegment ℝ c x := by
      rw [openSegment_eq_Ioo (hcx₂.trans h)]; exact ⟨hcx₂, h⟩
    have h4 := hf.2 hc hx ha.le hb.le hab
    rw [h5, h2, smul_eq_mul, smul_eq_mul] at h4
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le h3, mul_neg_of_pos_of_neg ha hc0]
  refine ⟨x₁, x₂, hux₁, hx₁c, hcx₂, hx₂v, fun x hx => ?_⟩
  rcases lt_trichotomy x x₁ with h | rfl | h
  · have h3 := hleft x hx h
    exact ⟨iff_of_false h3.not_gt fun h4 => h4.1.not_gt h,
      iff_of_false h3.ne' (not_or.2 ⟨h.ne, (h.trans (hx₁c.trans hcx₂)).ne⟩)⟩
  · exact ⟨iff_of_false h1.not_lt fun h4 => h4.1.false, iff_of_true h1 (Or.inl rfl)⟩
  rcases lt_trichotomy x x₂ with h' | rfl | h'
  · have h3 := hin x ⟨h, h'⟩
    exact ⟨iff_of_true h3 ⟨h, h'⟩, iff_of_false h3.ne (not_or.2 ⟨h.ne', h'.ne⟩)⟩
  · exact ⟨iff_of_false h2.not_lt fun h4 => h4.2.false, iff_of_true h2 (Or.inr rfl)⟩
  · have h3 := hright x hx h'
    exact ⟨iff_of_false h3.not_gt fun h4 => h4.2.not_gt h',
      iff_of_false h3.ne' (not_or.2 ⟨h.ne', h'.ne'⟩)⟩
