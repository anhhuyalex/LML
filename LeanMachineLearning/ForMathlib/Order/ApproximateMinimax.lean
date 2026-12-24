/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

import Mathlib.Tactic.Linarith

/-!
# Approximate values of a supremum of infima

A number `F` is equal to `⨆ i, ⨅ j, f i j` up to `ε` if some row of `f` is at least `F - ε`, and if
every row has an entry which is at most `F + ε`.
-/

public section

/-- **An approximate supremum of infima.** Suppose that for every `i` there is a `j` with
`f i j ≤ F + ε`, and that there is an `i` with `F ≤ f i j + ε` for all `j`. If every row of `f` is
bounded below, then `F` differs from `⨆ i, ⨅ j, f i j` by at most `ε`. The type of `j` can depend on
`i`, so the infimum can be over a set that depends on `i`. -/
theorem abs_sub_iSup_iInf_le {ι : Type*} {κ : ι → Type*} {f : ∀ i, κ i → ℝ}
    (hf : ∀ i, BddBelow (Set.range (f i))) {F ε : ℝ} (hlow : ∀ i, ∃ j, f i j ≤ F + ε)
    (hup : ∃ i, ∀ j, F ≤ f i j + ε) : |F - ⨆ i, ⨅ j, f i j| ≤ ε := by
  obtain ⟨i, hi⟩ := hup
  have : Nonempty ι := ⟨i⟩
  have : Nonempty (κ i) := ⟨(hlow i).choose⟩
  have h1 (i : ι) : ⨅ j, f i j ≤ F + ε := by
    obtain ⟨j, hj⟩ := hlow i
    exact (ciInf_le (hf i) j).trans hj
  have h2 : F - ε ≤ ⨆ i, ⨅ j, f i j :=
    (le_ciInf fun j => sub_le_iff_le_add.2 (hi j)).trans
      (le_ciSup (f := fun i => ⨅ j, f i j) ⟨F + ε, Set.forall_mem_range.2 h1⟩ i)
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [h2], by linarith only [ciSup_le h1]⟩
