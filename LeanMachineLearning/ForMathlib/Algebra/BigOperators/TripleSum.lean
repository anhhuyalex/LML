/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound

/-!
# Triple sums with `b, c ≠ a`

* `Finset.abs_sum_sum_erase_sum_erase_sub_le`: if the terms with three distinct indices are all
  within `B` of `x`, the triple sum is within `#s (#s - 1) (#s - 2) B` of the sum of the terms with
  `b = c`, plus `#s (#s - 1) (#s - 2) x`. This is the approximate version of
  `Finset.sum_sum_erase_sum_erase_eq_of_eq_of_distinct`; both follow from the split
  `Finset.sum_sum_erase_sum_erase_eq_add` and the count
  `Finset.sum_sum_erase_sum_erase_erase_const` of `OffDiag`.
-/

@[expose] public section

open Finset

/-- **Approximately constant terms of a triple sum.** In `∑_a ∑_{b ≠ a} ∑_{c ≠ a} f a b c`, if the
terms with `a, b, c` pairwise distinct are all within `B` of `x`, the sum differs from the terms
with `b = c` plus `#s (#s - 1) (#s - 2)` copies of `x` by at most `#s (#s - 1) (#s - 2) B`. -/
theorem Finset.abs_sum_sum_erase_sum_erase_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ι → ι → ℝ) (x B : ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ s.erase a, ∀ c ∈ (s.erase a).erase b, |f a b c - x| ≤ B) :
    |∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c -
        ∑ a ∈ s, ∑ b ∈ s.erase a, f a b b -
        ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * x| ≤
      ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * B := by
  have hE : ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c -
        ∑ a ∈ s, ∑ b ∈ s.erase a, f a b b -
        ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * x =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, (f a b c - x) := by
    rw [sum_sum_erase_sum_erase_eq_add s f]
    simp only [sum_sub_distrib, sum_sum_erase_sum_erase_erase_const, nsmul_eq_mul]
    ring
  have hB : ((s.card * (s.card - 1) * (s.card - 2) : ℕ) : ℝ) * B =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, B := by
    rw [sum_sum_erase_sum_erase_erase_const, nsmul_eq_mul]
  rw [hE, hB]
  exact abs_sum_le_sum_of_abs_le s fun a ha => abs_sum_le_sum_of_abs_le _ fun b hb =>
    abs_sum_le_sum_of_abs_le _ fun c hc => h a ha b hb c hc
