/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs

/-!
# The absolute value of a product, a sum and a difference of two bounded terms

`abs_mul_le_mul_of_abs_le`: if `|a| ≤ c` and `|b| ≤ d`, then `|a * b| ≤ c * d`. This is the
counterpart for ordered rings of Mathlib's `norm_mul_le_of_le`. With one bound for both factors it
reads `|a * b| ≤ c ^ 2` (`abs_mul_le_sq_of_abs_le`). In a linearly ordered additive group,
`|a + b| ≤ c + d` (`abs_add_le_add_of_abs_le`) and `|a - b| ≤ c + d` (`abs_sub_le_add_of_abs_le`).
`abs_mul_sub_mul_le_of_mul_eq_mul` compares two products that agree at another pair of points.
`abs_ite_le_of_nonneg` bounds a number that takes one of two nonnegative values.
-/

@[expose] public section

/-- If `|a| ≤ c` and `|b| ≤ d`, then `|a * b| ≤ c * d`. -/
theorem abs_mul_le_mul_of_abs_le {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    {a b c d : R} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a * b| ≤ c * d := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

/-- If `|a| ≤ c` and `|b| ≤ c`, then `|a * b| ≤ c ^ 2`. -/
theorem abs_mul_le_sq_of_abs_le {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    {a b c : R} (ha : |a| ≤ c) (hb : |b| ≤ c) : |a * b| ≤ c ^ 2 :=
  (abs_mul_le_mul_of_abs_le ha hb).trans_eq (sq c).symm

/-- If `|a| ≤ c` and `|b| ≤ d`, then `|a + b| ≤ c + d`. -/
theorem abs_add_le_add_of_abs_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {a b c d : G} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a + b| ≤ c + d :=
  (abs_add_le a b).trans (add_le_add ha hb)

/-- If `|a| ≤ c` and `|b| ≤ d`, then `|a - b| ≤ c + d`. -/
theorem abs_sub_le_add_of_abs_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {a b c d : G} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a - b| ≤ c + d :=
  (abs_sub a b).trans (add_le_add ha hb)

/-- If `a * x₀ = b * y₀`, then `a * x₁ - b * y₁` is small as soon as `x₁` is close to `x₀` and `y₁`
is close to `y₀`. -/
theorem abs_mul_sub_mul_le_of_mul_eq_mul {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    {a b x₀ x₁ y₀ y₁ c d ε δ : R} (h : a * x₀ = b * y₀) (ha : |a| ≤ c) (hb : |b| ≤ d)
    (hx : |x₁ - x₀| ≤ ε) (hy : |y₁ - y₀| ≤ δ) : |a * x₁ - b * y₁| ≤ c * ε + d * δ := by
  have e : a * x₁ - b * y₁ = a * (x₁ - x₀) - b * (y₁ - y₀) := by
    rw [mul_sub, mul_sub, h, sub_sub_sub_cancel_right]
  rw [e]
  exact abs_sub_le_add_of_abs_le (abs_mul_le_mul_of_abs_le ha hx) (abs_mul_le_mul_of_abs_le hb hy)

/-- If `0 ≤ b ≤ a ≤ c`, then a number that is `a` or `b` has absolute value at most `c`. -/
theorem abs_ite_le_of_nonneg {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {p : Prop} [Decidable p] {a b c : G} (hb : 0 ≤ b) (hba : b ≤ a) (hac : a ≤ c) :
    |if p then a else b| ≤ c := by
  split_ifs
  exacts [(abs_of_nonneg (hb.trans hba)).trans_le hac, (abs_of_nonneg hb).trans_le (hba.trans hac)]
