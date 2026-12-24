/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Iterate

/-!
# A quantity that one step does not increase

If `g (f x) ≤ g x` for every `x`, then `g` does not increase along the iterates of `f`. In contrast
to `Monotone.antitone_iterate_of_map_le`, the map `f` acts on a type without an order.
-/

public section

namespace Function

/-- If no step of `f` increases `g`, then `g` does not increase along the iterates of `f`. -/
theorem antitone_comp_iterate {α β : Type*} [Preorder β] {f : α → α} {g : α → β}
    (h : ∀ x, g (f x) ≤ g x) (x : α) : Antitone fun n => g (f^[n] x) :=
  antitone_nat_of_succ_le fun n => by simpa only [iterate_succ_apply'] using h (f^[n] x)

end Function
