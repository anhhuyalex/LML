/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.EReal.Basic

/-!
# The real part of an extended real number

`EReal.toReal` is not monotone, because `⊥.toReal = ⊤.toReal = 0`. An upper bound by a nonnegative
real number is still inherited by the real part.
-/

public section

/-- An extended real number which is at most the nonnegative real number `b` has a real part of at
most `b`. -/
theorem EReal.toReal_le_of_le_coe {a : EReal} {b : ℝ} (hb : 0 ≤ b) (h : a ≤ b) : a.toReal ≤ b := by
  induction a with
  | bot => simpa using hb
  | coe a => exact EReal.coe_le_coe_iff.1 h
  | top => exact absurd h (EReal.coe_lt_top b).not_ge
