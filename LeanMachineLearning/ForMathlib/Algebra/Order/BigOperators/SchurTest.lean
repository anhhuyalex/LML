/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The Schur test for a quadratic form

A bilinear form with nonnegative coefficients is bounded by the largest row sum and the largest
column sum of its matrix.

## Main results

* `Finset.sum_sum_mul_mul_le_of_sum_le`: the bound for two vectors.
-/

public section

namespace Finset

variable {ι κ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The Schur test.** If the coefficients `A i k` are nonnegative, the row sums are at most
`r` and the column sums are at most `c`, then
`∑ i, ∑ k, A i k * x i * y k ≤ (r * ∑ i, x i ^ 2 + c * ∑ k, y k ^ 2) / 2`. -/
theorem sum_sum_mul_mul_le_of_sum_le {s : Finset ι} {t : Finset κ} {A : ι → κ → R}
    (hA : ∀ i ∈ s, ∀ k ∈ t, 0 ≤ A i k) {r c : R} (hr : ∀ i ∈ s, ∑ k ∈ t, A i k ≤ r)
    (hc : ∀ k ∈ t, ∑ i ∈ s, A i k ≤ c) (x : ι → R) (y : κ → R) :
    ∑ i ∈ s, ∑ k ∈ t, A i k * x i * y k ≤
      (r * ∑ i ∈ s, x i ^ 2 + c * ∑ k ∈ t, y k ^ 2) / 2 := by
  have h1 : ∑ i ∈ s, ∑ k ∈ t, A i k * x i ^ 2 ≤ r * ∑ i ∈ s, x i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have h2 : ∑ i ∈ s, ∑ k ∈ t, A i k * y k ^ 2 ≤ c * ∑ k ∈ t, y k ^ 2 := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun k hk => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hc k hk) (sq_nonneg _)
  have h3 : 2 * ∑ i ∈ s, ∑ k ∈ t, A i k * x i * y k ≤
      ∑ i ∈ s, ∑ k ∈ t, A i k * x i ^ 2 + ∑ i ∈ s, ∑ k ∈ t, A i k * y k ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun k hk => ?_
    linear_combination mul_nonneg (hA i hi k hk) (sq_nonneg (x i - y k))
  linarith

end Finset
