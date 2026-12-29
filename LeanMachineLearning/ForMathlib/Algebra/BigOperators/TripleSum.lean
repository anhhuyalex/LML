/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

/-!
# Triple sums with `b, c ≠ a`

* `Finset.abs_sum_sum_erase_sum_erase_le`: the triple sum of terms bounded by `C` is at most
  `#s (#s - 1) (#s - 1) C` in absolute value (so it vanishes for `#s ≤ 1`).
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

/-- **Crude bound on a triple sum.** If `|f a b c| ≤ C` for all indices, then
`|∑_a ∑_{b ≠ a} ∑_{c ≠ a} f a b c| ≤ #s (#s - 1) (#s - 1) C`. -/
theorem Finset.abs_sum_sum_erase_sum_erase_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ι → ι → ℝ) {C : ℝ} (h : ∀ a b c, |f a b c| ≤ C) :
    |∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, f a b c| ≤
      ((s.card * (s.card - 1) * (s.card - 1) : ℕ) : ℝ) * C := by
  have ha (a : ι) (ha : a ∈ s) : ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, C =
      (((s.card - 1) * (s.card - 1) : ℕ) : ℝ) * C := by
    rw [sum_const, sum_const, card_erase_of_mem ha, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  calc _ ≤ ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, C :=
        abs_sum_le_sum_of_abs_le s fun a _ => abs_sum_le_sum_of_abs_le _ fun b _ =>
          abs_sum_le_sum_of_abs_le _ fun c _ => h a b c
    _ = _ := by
        rw [sum_congr rfl ha, sum_const, nsmul_eq_mul]
        push_cast
        ring
