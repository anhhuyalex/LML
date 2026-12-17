/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Sums over `Fin I` with a cutoff

A sum over `Fin i` is a sum over a larger `Fin I` in which the terms with index at least `i` are
replaced by zero. So sums with different numbers of terms can be compared on the same index set.

## Main results

* `Fin.sum_univ_ite_val_lt`: the sum with a cutoff.
* `Fin.sum_univ_abs_ite_sq_sub_ite_sq`: two cutoffs at `i` and `i'` differ at `|i - i'|` indices.
-/

@[expose] public section

/-- The terms of a sum over `Fin I` with index at least `i` are dropped. -/
theorem Fin.sum_univ_ite_val_lt {M : Type*} [AddCommMonoid M] {i I : ℕ} (h : i ≤ I) (f : ℕ → M) :
    ∑ k : Fin I, (if (k : ℕ) < i then f k else 0) = ∑ k : Fin i, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < i then f k else 0), Fin.sum_univ_eq_sum_range,
    ← Finset.sum_subset (Finset.range_subset_range.2 h)
      fun k _ hk => ite_eq_right fun hi => hk (Finset.mem_range.2 hi)]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.1 hk)

/-- The two cutoffs at `i` and `i'` differ at `|i - i'|` indices. -/
theorem Fin.sum_univ_abs_ite_sq_sub_ite_sq {i i' I : ℕ} (hi : i ≤ I) (hi' : i' ≤ I) :
    ∑ k : Fin I, |(if (k : ℕ) < i then (1 : ℝ) else 0) ^ 2 -
      (if (k : ℕ) < i' then 1 else 0) ^ 2| = |(i : ℝ) - i'| := by
  wlog h : i' ≤ i generalizing i i'
  · rw [abs_sub_comm (i : ℝ), ← this hi' hi (by omega)]
    exact Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
  have h1 := Fin.sum_univ_ite_val_lt hi fun _ => (1 : ℝ)
  have h2 := Fin.sum_univ_ite_val_lt hi' fun _ => (1 : ℝ)
  have h3 : (i' : ℝ) ≤ i := Nat.cast_le.2 h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1 h2
  rw [abs_of_nonneg (by linarith), ← h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | simp

