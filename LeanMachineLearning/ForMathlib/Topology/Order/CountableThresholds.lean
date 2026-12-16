/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.Basic

/-!
# Countably many thresholds in a second-countable linear order

* `exists_countable_forall_lt_exists_le_lt`: there is a countable set `D` such that for all `a < b`
  some `q ∈ D` satisfies `a ≤ q < b`. For the real numbers one can take the rational numbers.
-/

@[expose] public section

/-- In a second-countable linear order, countably many points `q` separate all pairs `a < b` in the
form `a ≤ q < b`. -/
theorem exists_countable_forall_lt_exists_le_lt (E : Type*) [LinearOrder E] [TopologicalSpace E]
    [OrderTopology E] [SecondCountableTopology E] :
    ∃ D : Set E, D.Countable ∧ ∀ a b, a < b → ∃ q ∈ D, a ≤ q ∧ q < b := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense E
  refine ⟨s ∪ {a | ∃ b, a ⋖ b}, hs.union countable_setOfPred_covBy_right, fun a b hab => ?_⟩
  by_cases h : a ⋖ b
  · exact ⟨a, .inr ⟨b, h⟩, le_rfl, hab⟩
  · obtain ⟨c, hac, hcb⟩ := (not_covBy_iff hab).1 h
    obtain ⟨q, hq, hqs⟩ := hd.exists_mem_open isOpen_Ioo ⟨c, hac, hcb⟩
    exact ⟨q, .inl hq, hqs.1.le, hqs.2⟩
