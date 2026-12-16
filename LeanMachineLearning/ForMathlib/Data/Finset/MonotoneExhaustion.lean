/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Exhaustion of a countable type by finite sets

A countable type is the union of an increasing sequence of finite sets, all containing a given
finite set (`Finset.exists_monotone_seq_forall_exists_mem`). This is how sums and Gibbs averages
over a countable configuration space are truncated to finite ones.
-/

@[expose] public section

namespace Finset

/-- **Finite exhaustion of a countable type:** the finite subsets of a countable type that contain
a given finite set have an increasing sequence that reaches every point. -/
theorem exists_monotone_seq_forall_exists_mem {α : Type*} [Countable α] (s : Finset α) :
    ∃ A : ℕ → Finset α, Monotone A ∧ (∀ a, ∃ m, a ∈ A m) ∧ ∀ m, s ⊆ A m := by
  classical
  obtain ⟨B, hB, hBt⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop (Finset α)
  refine ⟨fun m => s ∪ B m, fun m n h => union_subset_union_right (hB h), fun a => ?_,
    fun m => subset_union_left⟩
  obtain ⟨m, hm⟩ := (hBt.eventually_ge_atTop {a}).exists
  exact ⟨m, mem_union_right _ (singleton_subset_iff.1 hm)⟩

end Finset
