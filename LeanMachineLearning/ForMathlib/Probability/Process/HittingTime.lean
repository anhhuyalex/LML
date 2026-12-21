/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Dynamics.HittingTime

/-!
# Hitting times

Characterization of the event `hittingAfter f s n = i` for the deterministic hitting time
`Function.hittingAfter`. The hitting time of a process `u : ι → Ω → β` is
`fun ω ↦ hittingAfter (u · ω) s n`.
-/

@[expose] public section

namespace Function

variable {ι β : Type*} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι]
  {f : ι → β} {s : Set β} {n i : ι}

lemma hittingAfter_eq_coe_iff :
    hittingAfter f s n = i ↔ n ≤ i ∧ f i ∈ s ∧ ∀ j ∈ Set.Ico n i, f j ∉ s := by
  constructor
  · intro h
    have h_le := start_le_hittingAfter f s n
    have h_mem := hittingAfter_mem_of_ne_top (f := f) (A := s) (t₀ := n) (by simp [h])
    rw [h] at h_le h_mem
    exact ⟨mod_cast h_le, h_mem, fun j hj ↦ notMem_of_lt_hittingAfter hj.1 (h ▸ mod_cast hj.2)⟩
  · rintro ⟨hni, his, h⟩
    refine le_antisymm (hittingAfter_le_of_mem hni his) (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨j, hj, hjs⟩ := hittingAfter_lt_iff.1 hlt
    exact h j hj hjs

end Function
