/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Comparison for the differential inequalities `y' ≤ c y ^ (1 - p)` and `c y ^ (1 - p) ≤ y'`

For a positive function `y` and `p ≥ 0` these inequalities give linear bounds for `y ^ p`.
-/

public section

open Set

variable {y y' : ℝ → ℝ} {a t c p : ℝ}

/-- **Comparison for a power law, upper bound.** If `y > 0` and `y' ≤ c y ^ (1 - p)` with `p ≥ 0`,
then `y ^ p` grows at most linearly, with slope `p c`. -/
theorem rpow_le_of_hasDerivAt_le_rpow (hp : 0 ≤ p) (hat : a ≤ t) (hyc : ContinuousOn y (Icc a t))
    (hd : ∀ s ∈ Ioo a t, HasDerivAt y (y' s) s) (hy : ∀ s ∈ Icc a t, 0 < y s)
    (h : ∀ s ∈ Ioo a t, y' s ≤ c * y s ^ (1 - p)) :
    y t ^ p ≤ y a ^ p + p * c * (t - a) := by
  have hd' (s : ℝ) (hs : s ∈ interior (Icc a t)) := by
    rw [interior_Icc] at hs
    exact (hd s hs).rpow_const (p := p) (.inl (hy s (Ioo_subset_Icc_self hs)).ne')
  have key := (convex_Icc a t).image_sub_le_mul_sub_of_deriv_le (C := p * c)
    (hyc.rpow_const fun s hs => .inl (hy s hs).ne')
    (fun s hs => (hd' s hs).differentiableAt.differentiableWithinAt) (fun s hs => by
      have hs' := interior_Icc.subset hs
      have h0 := hy s (interior_subset hs)
      have h1 : y s ^ (1 - p) * y s ^ (p - 1) = 1 := by
        rw [← Real.rpow_add h0]
        simp
      rw [(hd' s hs).deriv]
      calc y' s * p * y s ^ (p - 1) ≤ c * y s ^ (1 - p) * p * y s ^ (p - 1) := by
            gcongr
            exact h s hs'
        _ = p * c := by linear_combination p * c * h1)
    a (left_mem_Icc.2 hat) t (right_mem_Icc.2 hat) hat
  linarith

/-- **Comparison for a power law, lower bound.** If `y > 0` and `c y ^ (1 - p) ≤ y'` with `p ≥ 0`,
then `y ^ p` grows at least linearly, with slope `p c`. -/
theorem le_rpow_of_rpow_le_hasDerivAt (hp : 0 ≤ p) (hat : a ≤ t) (hyc : ContinuousOn y (Icc a t))
    (hd : ∀ s ∈ Ioo a t, HasDerivAt y (y' s) s) (hy : ∀ s ∈ Icc a t, 0 < y s)
    (h : ∀ s ∈ Ioo a t, c * y s ^ (1 - p) ≤ y' s) :
    y a ^ p + p * c * (t - a) ≤ y t ^ p := by
  have hd' (s : ℝ) (hs : s ∈ interior (Icc a t)) := by
    rw [interior_Icc] at hs
    exact (hd s hs).rpow_const (p := p) (.inl (hy s (Ioo_subset_Icc_self hs)).ne')
  have key := (convex_Icc a t).mul_sub_le_image_sub_of_le_deriv (C := p * c)
    (hyc.rpow_const fun s hs => .inl (hy s hs).ne')
    (fun s hs => (hd' s hs).differentiableAt.differentiableWithinAt) (fun s hs => by
      have hs' := interior_Icc.subset hs
      have h0 := hy s (interior_subset hs)
      have h1 : y s ^ (1 - p) * y s ^ (p - 1) = 1 := by
        rw [← Real.rpow_add h0]
        simp
      rw [(hd' s hs).deriv]
      calc p * c = c * y s ^ (1 - p) * p * y s ^ (p - 1) := by linear_combination -p * c * h1
        _ ≤ y' s * p * y s ^ (p - 1) := by
            gcongr
            exact h s hs')
    a (left_mem_Icc.2 hat) t (right_mem_Icc.2 hat) hat
  linarith
