/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Casts of units of `ℤ` into a ring

A unit of `ℤ` (a sign `±1`) cast into any ring squares to one.  This is the cast form of Mathlib's
`Int.units_mul_self`, used for spin (hypercube) coordinates.

## Main results

* `Int.cast_units_mul_self`: `(u : R) * (u : R) = 1` for `u : ℤˣ` and any ring `R`.
-/

@[expose] public section

namespace Int

/-- A unit of `ℤ` cast into any ring squares to one. -/
theorem cast_units_mul_self {R : Type*} [Ring R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

end Int
