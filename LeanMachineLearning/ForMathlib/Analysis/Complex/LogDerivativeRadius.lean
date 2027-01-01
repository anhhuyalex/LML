/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The radius of convergence of the solution of `g' = g f'`

If `f` has a positive radius of convergence and the formal power series `g` satisfies `g' = g f'`,
so that formally `g = g(0) exp (f - f(0))`, then `g` has a positive radius of convergence. The proof
majorizes the recursion of the coefficients.
-/

public section

open Finset PowerSeries

namespace PowerSeries

variable {𝕜 : Type*} [RCLike 𝕜] {f g : 𝕜⟦X⟧}

/-- The recursion `(n + 1) g (n + 1) = ∑ k ≤ n, g k (n - k + 1) f (n - k + 1)` of a solution of
`g' = g f'` gives a bound of each coefficient by a convolution. -/
lemma norm_coeff_succ_le_of_derivative_eq_mul
    (h : derivative (R := 𝕜) g = g * derivative (R := 𝕜) f) (n : ℕ) :
    ‖coeff (n + 1) g‖ ≤ ∑ k ∈ range (n + 1), ‖coeff k g‖ * ‖coeff (n - k + 1) f‖ := by
  have hn := congrArg (coeff n) h
  rw [coeff_derivative, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i g * coeff j (derivative (R := 𝕜) f))] at hn
  have hnorm (m : ℕ) : ‖(m : 𝕜) + 1‖ = m + 1 := by
    rw [← Nat.cast_add_one, RCLike.norm_natCast, Nat.cast_add_one]
  refine le_of_mul_le_mul_right ?_ (n.cast_add_one_pos (α := ℝ))
  rw [← hnorm n, ← norm_mul, hn, hnorm n, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  rw [coeff_derivative, norm_mul, norm_mul, hnorm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right (n.sub_le k) 1)
    (by positivity)

/-- **A solution of `g' = g f'` converges where `f` does.** If `f` has a positive radius of
convergence then so does `g`. -/
theorem exists_summable_norm_coeff_of_derivative_eq_mul
    (h : derivative (R := 𝕜) g = g * derivative (R := 𝕜) f) {r : ℝ} (hr : 0 < r)
    (hf : Summable fun n ↦ ‖coeff n f‖ * r ^ n) :
    ∃ s > (0 : ℝ), Summable fun n ↦ ‖coeff n g‖ * s ^ n := by
  set M := ∑' n, ‖coeff n f‖ * r ^ n with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun n ↦ by positivity
  set t : ℝ := (2 * M + 2)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set s := r * t with hs
  have hs0 : 0 < s := mul_pos hr ht0
  set a : ℕ → ℝ := fun n ↦ ‖coeff n g‖ * s ^ n with ha
  set b : ℕ → ℝ := fun m ↦ ‖coeff (m + 1) f‖ * s ^ (m + 1) with hb
  have hb_sum (N : ℕ) : ∑ m ∈ range N, b m ≤ 1 / 2 := by
    have h1 (m : ℕ) : b m ≤ t * (‖coeff (m + 1) f‖ * r ^ (m + 1)) := by
      simp only [hb, hs, mul_pow]
      rw [mul_left_comm t, mul_comm t]
      gcongr
      exact pow_le_of_le_one ht0.le ht1 m.succ_ne_zero
    refine (sum_le_sum fun m _ ↦ h1 m).trans ?_
    have h2 : ∑ m ∈ range N, ‖coeff (m + 1) f‖ * r ^ (m + 1) ≤ M := by
      have h3 := hf.sum_le_tsum (range (N + 1)) fun n _ ↦ by positivity
      rw [sum_range_succ', ← hM] at h3
      exact (le_add_of_nonneg_right (by positivity)).trans h3
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h2 ht0.le).trans ?_
    rw [ht, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hstep (n : ℕ) : a (n + 1) ≤ ∑ k ∈ range (n + 1), a k * b (n - k) := by
    refine (mul_le_mul_of_nonneg_right (norm_coeff_succ_le_of_derivative_eq_mul h n)
      (pow_nonneg hs0.le _)).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : n + 1 = k + (n - k + 1) := by have := mem_range.1 hk; lia
    simp only [ha, hb]
    rw [mul_mul_mul_comm, ← pow_add, ← hk']
  have hbound (N : ℕ) : ∑ n ∈ range N, a n ≤ 2 * a 0 := by
    induction N with
    | zero => simp [ha]
    | succ N ih =>
      have h1 : ∑ n ∈ range N, a (n + 1) ≤ (∑ k ∈ range N, a k) * (1 / 2) := by
        refine (sum_le_sum fun n _ ↦ hstep n).trans ?_
        rw [sum_range_diag_flip N fun k m ↦ a k * b m, sum_mul]
        refine sum_le_sum fun k _ ↦ ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hb_sum _) (by positivity)
      rw [sum_range_succ']
      linarith
  exact ⟨s, hs0, summable_of_sum_range_le (fun n ↦ by positivity) hbound⟩

end PowerSeries
