/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Riemann sums of a monotone function on the unit interval

Mathlib compares sums and integrals over intervals with integer endpoints. This file rescales the
comparison to the mesh `1 / n` of `[0, 1]`, which gives an explicit error bound.
-/

public section

open Set intervalIntegral

/-- **Right Riemann sum of an antitone function.** It lies below the integral, within
`(f 0 - f 1) / n` of it. -/
theorem AntitoneOn.sum_div_mem_Icc_integral {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 1)) {n : ℕ}
    (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n, f ((i + 1) / n)) / n ∈
      Icc ((∫ x in (0 : ℝ)..1, f x) - (f 0 - f 1) / n) (∫ x in (0 : ℝ)..1, f x) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hg : AntitoneOn (fun x : ℝ => f (x / n)) (Icc 0 (0 + n)) := by
    have hmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (0 + n)) : x / n ∈ Icc (0 : ℝ) 1 := by
      rw [zero_add] at hx
      exact ⟨div_nonneg hx.1 hn0.le, (div_le_one hn0).2 hx.2⟩
    exact fun x hx y hy hxy => hf (hmem x hx) (hmem y hy) (div_le_div_of_nonneg_right hxy hn0.le)
  have h1 := hg.sum_le_integral
  have h2 := hg.integral_le_sum
  have hI : ∫ x in (0 : ℝ)..0 + n, f (x / n) = n * ∫ x in (0 : ℝ)..1, f x := by
    rw [zero_add, integral_comp_div _ hn0.ne', zero_div, div_self hn0.ne', smul_eq_mul]
  have hshift : ∑ i ∈ Finset.range n, f (i / n) =
      (∑ i ∈ Finset.range n, f ((i + 1) / n)) + (f 0 - f 1) := by
    have h := Finset.sum_range_succ' (fun i : ℕ => f (i / n)) n
    rw [Finset.sum_range_succ, div_self hn0.ne'] at h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div] at h
    linarith
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h1 h2 hI
  rw [hI] at h1 h2
  rw [hshift] at h2
  refine ⟨?_, (div_le_iff₀' hn0).2 h1⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀' hn0]
  exact h2
