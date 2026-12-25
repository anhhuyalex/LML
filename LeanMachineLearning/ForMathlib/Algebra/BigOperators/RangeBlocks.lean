/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sums over a range that is divided into blocks of equal length

* `Finset.sum_range_mul_div`: a sum over `q < M * N` whose terms depend only on the block `q / M`.
-/

public section

namespace Finset

/-- A sum over `N` blocks of `M` indices. If the term depends only on the block, the sum is `M`
times the sum over the blocks. -/
theorem sum_range_mul_div {A : Type*} [AddCommMonoid A] {M : ℕ} (hM : 0 < M) (g : ℕ → A) (N : ℕ) :
    ∑ q ∈ range (M * N), g (q / M) = M • ∑ p ∈ range N, g p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : ∑ i ∈ range M, g ((M * N + i) / M) = ∑ _i ∈ range M, g N :=
      sum_congr rfl fun i hi => by
        rw [Nat.mul_add_div hM, Nat.div_eq_of_lt (mem_range.1 hi), add_zero]
    calc ∑ q ∈ range (M * (N + 1)), g (q / M)
        = ∑ q ∈ range (M * N), g (q / M) + ∑ i ∈ range M, g ((M * N + i) / M) := by
          rw [mul_add_one, sum_range_add]
      _ = M • ∑ p ∈ range N, g p + M • g N := by rw [ih, h, sum_const, card_range]
      _ = _ := by rw [sum_range_succ, nsmul_add]

end Finset
