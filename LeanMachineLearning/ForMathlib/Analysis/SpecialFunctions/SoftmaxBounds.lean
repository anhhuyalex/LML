/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic

/-!
# The softmax weight of an index that does not have the unique largest score

* `TauCeti.softmax_le_half_of_le`: if another index has at least the score of `i`, then the softmax
  weight of `i` is at most `1 / 2`.

The statement is elementary and is not taken from a source.
-/

public section

namespace TauCeti

/-- If some other index `j` has a score at least as large as the score of `i`, then the softmax
weight of `i` is at most `1 / 2`. -/
theorem softmax_le_half_of_le {ι : Type*} [Fintype ι] {z : ι → ℝ} {i j : ι} (hij : i ≠ j)
    (h : z i ≤ z j) : softmax z i ≤ 1 / 2 := by
  classical
  have : Nonempty ι := ⟨i⟩
  have h1 : softmax z i ≤ softmax z j := by
    simp only [softmax_apply]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 h)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have h2 : softmax z i + softmax z j ≤ ∑ k, softmax z k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => (softmax_pos z k).le
  rw [sum_softmax] at h2
  linarith

end TauCeti
