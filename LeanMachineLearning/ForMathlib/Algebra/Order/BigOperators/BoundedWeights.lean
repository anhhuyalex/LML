/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

/-!
# Weighted sums with bounded weights

A sum `∑ i, x i * w i` with `x i ≤ 1` and weights `0 ≤ w i ≤ b` is at most `r * ∑ i, w i` plus `b`
times the number of indices with `x i > r`. So it is small if the weights are bounded and only few
of the numbers `x i` are not small.

## Main results

* `Finset.sum_mul_le_add_mul_card`
-/

public section

/-- **A weighted sum with bounded weights:** if `x i ≤ 1`, `0 ≤ w i ≤ b` and the weights have a sum
of at most `t`, then `∑ i, x i * w i ≤ r * t + b * #{i | r < x i}` for every `r ≥ 0`. -/
theorem Finset.sum_mul_le_add_mul_card {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) {x w : ι → R} {b r t : R} (hx : ∀ i ∈ s, x i ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ b) (ht : ∑ i ∈ s, w i ≤ t) (hr : 0 ≤ r) :
    ∑ i ∈ s, x i * w i ≤ r * t + b * (s.filter fun i => r < x i).card := by
  have h (i : ι) (hi : i ∈ s) : x i * w i ≤ r * w i + if r < x i then b else 0 := by
    obtain ⟨h1, h2⟩ := hw i hi
    split_ifs with h3
    · exact ((mul_le_of_le_one_left h1 (hx i hi)).trans h2).trans
        (le_add_of_nonneg_left (mul_nonneg hr h1))
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_right (not_lt.1 h3) h1
  calc ∑ i ∈ s, x i * w i ≤ ∑ i ∈ s, (r * w i + if r < x i then b else 0) :=
        Finset.sum_le_sum h
    _ = r * ∑ i ∈ s, w i + b * (s.filter fun i => r < x i).card := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_comm b]
    _ ≤ _ := by gcongr
