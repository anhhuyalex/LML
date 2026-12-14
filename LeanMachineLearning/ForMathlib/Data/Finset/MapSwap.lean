/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Basic

/-!
# Mapping a finset by a transposition

The transposition `Equiv.swap x y` of two elements `x, y ∈ s` maps `s` to itself
(`Finset.map_swap_of_mem`) and `s.erase x` to `s.erase y` (`Finset.map_erase_swap`). These are
the relabellings behind "by symmetry" arguments over remaining index sets.
-/

@[expose] public section

namespace Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}

/-- A transposition of two elements of `s` maps `s` to itself. -/
theorem map_swap_of_mem (hx : x ∈ s) (hy : y ∈ s) : s.map (Equiv.swap x y).toEmbedding = s :=
  map_perm fun z hz => by
    rcases (Equiv.swap_apply_ne_self_iff.1 hz).2 with rfl | rfl <;> assumption

/-- The transposition of `x, y ∈ s` maps `s.erase x` to `s.erase y`. -/
theorem map_erase_swap (hx : x ∈ s) (hy : y ∈ s) :
    (s.erase x).map (Equiv.swap x y).toEmbedding = s.erase y := by
  rw [map_erase, map_swap_of_mem hx hy]
  simp

end Finset
