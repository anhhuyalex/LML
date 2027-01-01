/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Elements whose square is a multiple of themselves

For `x` with `x * x = t • x` in an algebra over a commutative ring, the element `a • 1 + x` has the
inverse `a⁻¹ • (1 - (a + t)⁻¹ • x)` whenever `a` and `a + t` are invertible. Idempotents (`t = 1`)
and rank one matrices `u wᵀ` (`t = w ⬝ᵥ u`, the Sherman–Morrison formula) are examples.

* `smul_one_add_mul_smul_one_sub_smul_eq_one`
-/

public section

/-- If `x * x = t • x`, `a * b = 1` and `(a + t) * c = 1`, then `b • (1 - c • x)` is a right
inverse of `a • 1 + x`. -/
theorem smul_one_add_mul_smul_one_sub_smul_eq_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {x : A} {a b c t : R} (hx : x * x = t • x) (hab : a * b = 1) (hc : (a + t) * c = 1) :
    (a • 1 + x) * (b • (1 - c • x)) = 1 := by
  have h : a • 1 + x - c • (a • x + t • x) = a • (1 : A) := by
    rw [← add_smul, smul_smul, mul_comm c, hc, one_smul, add_sub_cancel_right]
  rw [mul_smul_comm, mul_sub, mul_one, mul_smul_comm, add_mul, smul_mul_assoc, one_mul, hx, h,
    smul_smul, mul_comm, hab, one_smul]
