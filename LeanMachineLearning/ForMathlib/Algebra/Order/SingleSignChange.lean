/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Power sums whose coefficients change sign once

If the coefficients `e k` are nonnegative below an index `m` and nonpositive from `m` on, then on
`[0, 1]` the sum `∑ e k x ^ k` is at least `x ^ m` times its value at `1`. In particular it is
nonnegative on `[0, 1]` as soon as it is nonnegative at `1`.

## Main results

* `Finset.pow_mul_sum_le_sum_mul_pow_of_sign_change`
-/

public section

/-- **One sign change**: `x ^ m * ∑ e k ≤ ∑ e k * x ^ k` on `[0, 1]` if `e` is nonnegative below
`m` and nonpositive from `m` on. -/
theorem Finset.pow_mul_sum_le_sum_mul_pow_of_sign_change {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ℕ) {e : ℕ → R} {m : ℕ} (h₁ : ∀ k ∈ s, k < m → 0 ≤ e k)
    (h₂ : ∀ k ∈ s, m ≤ k → e k ≤ 0) {x : R} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ^ m * ∑ k ∈ s, e k ≤ ∑ k ∈ s, e k * x ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_comm]
  rcases lt_or_ge k m with h | h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx₀ hx₁ h.le) (h₁ k hk h)
  · exact mul_le_mul_of_nonpos_left (pow_le_pow_of_le_one hx₀ hx₁ h) (h₂ k hk h)
