/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Card

/-!
# A finite set from its parity and all elements but one

The membership of one element of a finite set is determined by the parity of the cardinality and the
other elements.

## Main results

* `Finset.eq_of_erase_eq_of_even_card_iff`.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- Finite sets whose cardinalities have the same parity and which agree away from one point are
equal. -/
theorem eq_of_erase_eq_of_even_card_iff {s t : Finset α} {a : α} (h : s.erase a = t.erase a)
    (hpar : Even #s ↔ Even #t) : s = t := by
  have hiff : a ∈ s ↔ a ∈ t := by
    have h1 := congrArg card h
    rw [card_erase_eq_ite, card_erase_eq_ite] at h1
    rw [Nat.even_iff, Nat.even_iff] at hpar
    split_ifs at h1 with ha hb hb
    · exact iff_of_true ha hb
    · have := card_pos.2 ⟨_, ha⟩
      omega
    · have := card_pos.2 ⟨_, hb⟩
      omega
    · exact iff_of_false ha hb
  ext x
  by_cases hx : x = a
  · rwa [hx]
  · simpa [hx] using Finset.ext_iff.1 h x

end Finset
