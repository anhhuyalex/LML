/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax

/-!
# The absolute value of a point between two points

`abs_le_abs_add_abs_of_le_of_le`: if `a ≤ x ≤ b`, then `|x| ≤ |a| + |b|`. The bound
`|x| ≤ max |a| |b|` is `abs_le_max_abs_abs` in Mathlib. The sum is the convenient form for dominated
convergence, because it is integrable whenever `a` and `b` are integrable functions.
-/

public section

/-- A point between `a` and `b` is at most `|a| + |b|` in absolute value. -/
theorem abs_le_abs_add_abs_of_le_of_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {a b x : G} (ha : a ≤ x) (hb : x ≤ b) : |x| ≤ |a| + |b| :=
  (abs_le_max_abs_abs ha hb).trans (max_le_add_of_nonneg (abs_nonneg a) (abs_nonneg b))
