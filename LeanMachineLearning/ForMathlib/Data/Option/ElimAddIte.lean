/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Option.Basic

/-!
# Adding at one point to a function on `Option`

Adding a value at one point of `Option α` commutes with `Option.elim'`.
-/

@[expose] public section

namespace Option

variable {α M : Type*} [AddZeroClass M]

/-- Adding at a point `some a` modifies the function and leaves the value at `none`. -/
theorem elim'_add_ite_some [DecidableEq α] (b : M) (g : α → M) (a : α) (k : M) (i : Option α)
    [Decidable (i = some a)] :
    Option.elim' b g i + (if i = some a then k else 0) =
      Option.elim' b (fun j => g j + if j = a then k else 0) i := by
  cases i <;> simp

/-- Adding at the point `none` modifies the value at `none` and leaves the function. -/
theorem elim'_add_ite_none (b : M) (g : α → M) (k : M) (i : Option α) [Decidable (i = none)] :
    Option.elim' b g i + (if i = none then k else 0) = Option.elim' (b + k) g i := by
  cases i <;> simp

end Option
