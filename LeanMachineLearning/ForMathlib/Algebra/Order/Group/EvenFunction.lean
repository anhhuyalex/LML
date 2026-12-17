/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# Even functions and the absolute value

An even function on a linearly ordered group takes the same value at `|x|` and at `x`.
-/

@[expose] public section

/-- An even function takes the same value at `|x|` and at `x`. -/
theorem Function.Even.apply_abs {α β : Type*} [AddGroup α] [LinearOrder α] {f : α → β}
    (hf : f.Even) (x : α) : f |x| = f x := by
  rcases abs_choice x with e | e <;> rw [e]
  exact hf x
