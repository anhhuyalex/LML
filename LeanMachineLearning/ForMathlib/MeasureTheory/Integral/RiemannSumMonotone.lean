/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Riemann sums of functions with increments bounded by a monotone function

Let `h` be a function on `[a, b]` such that `‖h t - h s‖ ≤ g t - g s` for `s ≤ t`. Then `g` is
nondecreasing, and the Riemann sum of `h` for a partition with mesh `m` differs from the integral of
`h` by at most `m * (g b - g a)`. Examples are a monotone function `h = g`, and sums, differences
and products of bounded monotone functions.

## Main results

* `norm_sum_smul_sub_intervalIntegral_le`: a general partition.
* `tendsto_sum_smul_intervalIntegral`: the partition of `[0, T]` into `N` equal parts for `N → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ → E} {g : ℝ → ℝ}

/-- **Riemann sums with the left endpoints.** If the increments of `h` are bounded by the increments
of `g`, then the error is at most the mesh `m` times the increment of `g`. -/
theorem norm_sum_smul_sub_intervalIntegral_le [CompleteSpace E] {N : ℕ} {τ : ℕ → ℝ} {m : ℝ}
    (hτ : ∀ p < N, τ p ≤ τ (p + 1)) (hm : ∀ p < N, τ (p + 1) - τ p ≤ m)
    (hh : ∀ p < N, IntervalIntegrable h volume (τ p) (τ (p + 1)))
    (hg : ∀ p < N, ∀ t ∈ Icc (τ p) (τ (p + 1)), ‖h t - h (τ p)‖ ≤ g (τ (p + 1)) - g (τ p)) :
    ‖∑ p ∈ Finset.range N, (τ (p + 1) - τ p) • h (τ p) - ∫ t in τ 0..τ N, h t‖ ≤
      m * (g (τ N) - g (τ 0)) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals hh, ← Finset.sum_sub_distrib,
    ← Finset.sum_range_sub (fun p => g (τ p)), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hp := Finset.mem_range.1 hp
  have h0 := (norm_nonneg _).trans (hg p hp _ (left_mem_Icc.2 (hτ p hp)))
  rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub intervalIntegrable_const
    (hh p hp)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := g (τ (p + 1)) - g (τ p))
    fun t ht => ?_).trans ?_
  · rw [uIoc_of_le (hτ p hp)] at ht
    rw [norm_sub_rev]
    exact hg p hp t (Ioc_subset_Icc_self ht)
  · rw [abs_of_nonneg (sub_nonneg.2 (hτ p hp)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hm p hp) h0

/-- **Convergence of Riemann sums** for the partition of `[0, T]` into `N` equal parts. -/
theorem tendsto_sum_smul_intervalIntegral [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    (hh : IntervalIntegrable h volume 0 T)
    (hg : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖h t - h s‖ ≤ g t - g s) :
    Tendsto (fun N : ℕ => ∑ p ∈ Finset.range N, (T / N) • h (p * (T / N))) atTop
      (𝓝 (∫ t in 0..T, h t)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat T).mul_const (g T - g 0)))
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hd : 0 ≤ T / N := by positivity
  have hNd : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN)
  have hstep (p : ℕ) : ((p + 1 : ℕ) : ℝ) * (T / N) - p * (T / N) = T / N := by push_cast; ring
  have hle (p : ℕ) : (p : ℝ) * (T / N) ≤ (p + 1 : ℕ) * (T / N) := by linarith [hstep p]
  have hmem {p : ℕ} (hp : p ≤ N) : (p : ℝ) * (T / N) ∈ Icc 0 T := by
    refine ⟨by positivity, le_of_le_of_eq ?_ hNd⟩
    gcongr
  have key := norm_sum_smul_sub_intervalIntegral_le (h := h) (g := g) (N := N)
    (τ := fun p => p * (T / N)) (m := T / N) (fun p _ => hle p) (fun p _ => (hstep p).le)
    (fun p hp => hh.mono_set (by
      rw [uIcc_of_le (hle p), uIcc_of_le hT]
      exact Icc_subset_Icc (hmem hp.le).1 (hmem hp).2))
    fun p hp t ht => ?_
  · simpa only [hstep, hNd, Nat.cast_zero, zero_mul] using key
  · have ht' : t ∈ Icc 0 T := ⟨(hmem hp.le).1.trans ht.1, ht.2.trans (hmem hp).2⟩
    have h1 := hg _ (hmem hp.le) _ ht' ht.1
    have h2 := (norm_nonneg _).trans (hg _ ht' _ (hmem hp) ht.2)
    exact h1.trans (by linarith)
