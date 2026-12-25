/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.SymmDiff

/-!
# Symmetric difference with a singleton

Flipping the membership of one element: it is erased if present and inserted if absent. Tau Ceti has
a private copy in `TauCeti/LinearAlgebra/RootSystem/SimplyConnectedRootDatum/D/SpinWeight.lean`.

## Main results

* `Finset.symmDiff_singleton`.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

theorem symmDiff_singleton (s : Finset α) (a : α) :
    symmDiff s {a} = if a ∈ s then s.erase a else insert a s := by
  ext b
  by_cases ha : a ∈ s <;> by_cases hb : b = a <;> simp [mem_symmDiff, ha, hb]

end Finset
