/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv

/-!
# Function values from the sign of a derivative

* `exists_gt_of_hasDerivAt_pos`: a positive derivative at `a` gives a point `x > a` with
  `f a < f x`.
* `deriv_sub_deriv_gt_of_convex`: for a convex function vanishing at `0`, a lower bound on `ψ λ` or
  on `ψ (-λ)` separates the derivatives at `λ` and `-λ` (Talagrand, last line of the proof of
  Proposition 1.9.7).
* `IsLocalMinOn.hasDerivWithinAt_Ici_nonneg`, `IsLocalMinOn.hasDerivWithinAt_Iic_nonpos`: the
  one-sided first-derivative test at a minimum. Current Mathlib has both under these names and
  with these statements; the pinned version does not, so drop them at the next Mathlib update.
-/

@[expose] public section

/-- A positive derivative at `a` gives a point to the right of `a` where `f` is larger. -/
lemma exists_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {c a : ℝ} (hd : HasDerivAt f c a) (hc : 0 < c) :
    ∃ x : ℝ, a < x ∧ f a < f x := by
  have ht := hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hc)
  rcases (ht.and self_mem_nhdsWithin).exists with ⟨t, ht_slope, ht_pos⟩
  refine ⟨a + t, lt_add_of_pos_right a ht_pos, ?_⟩
  rw [smul_eq_mul] at ht_slope
  exact sub_pos.1 ((mul_pos_iff_of_pos_left (inv_pos.2 ht_pos)).1 ht_slope)

/-- **Derivative separation from a one-sided bound.**  Let `ψ` be convex on `[-λ, λ]` with
`ψ 0 = 0`, with derivatives `d₋`, `d₀`, `d₊` at `-λ`, `0`, `λ`.  If `ψ λ > λ d₀ + c λ`, or
`ψ (-λ) > -λ d₀ + c λ`, then `d₊ - d₋ > c`.  (Talagrand, last line of the proof of
Proposition 1.9.7.) -/
theorem deriv_sub_deriv_gt_of_convex {ψ : ℝ → ℝ} {lam c dm d0 dp : ℝ} (hlam : 0 < lam)
    (hc : ConvexOn ℝ (Set.Icc (-lam) lam) ψ) (hdm : HasDerivAt ψ dm (-lam))
    (hd0 : HasDerivAt ψ d0 0) (hdp : HasDerivAt ψ dp lam) (h0 : ψ 0 = 0)
    (h : lam * d0 + c * lam < ψ lam ∨ -lam * d0 + c * lam < ψ (-lam)) :
    c < dp - dm := by
  have hm : -lam ∈ Set.Icc (-lam) lam := ⟨le_rfl, by linarith⟩
  have hz : (0 : ℝ) ∈ Set.Icc (-lam) lam := ⟨by linarith, hlam.le⟩
  have hp : lam ∈ Set.Icc (-lam) lam := ⟨by linarith, le_rfl⟩
  have hneg : -lam < 0 := by linarith
  have s1 := hc.le_slope_of_hasDerivAt hm hz hneg hdm
  have s2 := hc.slope_le_of_hasDerivAt hm hz hneg hd0
  have s3 := hc.le_slope_of_hasDerivAt hz hp hlam hd0
  have s4 := hc.slope_le_of_hasDerivAt hz hp hlam hdp
  rw [slope_def_field, h0, zero_sub, zero_sub, neg_neg] at s1 s2
  rw [slope_def_field, h0, sub_zero, sub_zero] at s3 s4
  rw [le_div_iff₀ hlam] at s1
  rw [div_le_iff₀ hlam] at s2 s4
  rw [le_div_iff₀ hlam] at s3
  rcases h with h | h <;> nlinarith

open Filter Topology Set in
/-- **One-sided first-derivative test on the right.** If `f` has a local minimum on `[a, ∞)` at
`a`, its right derivative at `a` is nonnegative. -/
theorem IsLocalMinOn.hasDerivWithinAt_Ici_nonneg {f : ℝ → ℝ} {f' a : ℝ}
    (h : IsLocalMinOn f (Ici a) a) (hf : HasDerivWithinAt f f' (Ici a) a) : 0 ≤ f' := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hf
  rw [Ici_sdiff_left] at hs
  refine ge_of_tendsto hs ?_
  filter_upwards [nhdsWithin_mono a Ioi_subset_Ici_self h, self_mem_nhdsWithin] with y hy hya
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 (le_of_lt hya))

open Filter Topology Set in
/-- **One-sided first-derivative test on the left.** If `f` has a local minimum on `(-∞, a]` at
`a`, its left derivative at `a` is nonpositive. -/
theorem IsLocalMinOn.hasDerivWithinAt_Iic_nonpos {f : ℝ → ℝ} {f' a : ℝ}
    (h : IsLocalMinOn f (Iic a) a) (hf : HasDerivWithinAt f f' (Iic a) a) : f' ≤ 0 := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hf
  rw [Iic_sdiff_right] at hs
  refine le_of_tendsto hs ?_
  filter_upwards [nhdsWithin_mono a Iio_subset_Iic_self h, self_mem_nhdsWithin] with y hy hya
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hy) (sub_nonpos.2 (le_of_lt hya))
