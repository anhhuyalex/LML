/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The tangent-line inequality for a power

Convexity of `x ↦ x ^ p` on `[0, ∞)` (on `ℝ` for even `p`) says that the graph lies above its
tangent line at `y`: `x ^ p ≥ y ^ p + p y ^ (p - 1) (x - y)`, that is
`x ^ p - p x y ^ (p - 1) + (p - 1) y ^ p ≥ 0`. This is the sign fact behind the Franz-Leone bound
(Talagrand, Lemma 6.5.5), where it is applied to every term of a power series. The proof is
Bernoulli's inequality.

## Main declarations

* `zero_le_pow_sub_mul_pow_pred_add`: the inequality for `x, y ≥ 0`.
* `zero_le_pow_sub_mul_pow_pred_add_of_even`: the inequality for all `x, y` if `p` is even.
-/

@[expose] public section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Tangent-line inequality for a power on the nonnegative half line:**
`x ^ p - p x y ^ (p - 1) + (p - 1) y ^ p ≥ 0` for `x, y ≥ 0`. -/
theorem zero_le_pow_sub_mul_pow_pred_add {x y : 𝕜} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    0 ≤ x ^ p - p * x * y ^ (p - 1) + (p - 1) * y ^ p := by
  rcases hy.eq_or_lt with rfl | hy
  · rcases p with _ | p
    · simp
    · rcases p with _ | p
      · simp
      · rw [zero_pow (by omega), zero_pow (by omega)]
        simpa using pow_nonneg hx (p + 2)
  · have hb := one_add_mul_le_pow (a := x / y - 1) (by have := div_nonneg hx hy.le; linarith) p
    have h2 := mul_le_mul_of_nonneg_left hb (pow_nonneg hy.le p)
    rcases p with _ | p
    · simp
    · have e1 : y ^ (p + 1) * (1 + ((p + 1 : ℕ) : 𝕜) * (x / y - 1)) =
          y ^ (p + 1) + (p + 1) * x * y ^ p - (p + 1) * y ^ (p + 1) := by
        push_cast
        field_simp
        ring
      have e2 : y ^ (p + 1) * (1 + (x / y - 1)) ^ (p + 1) = x ^ (p + 1) := by
        rw [add_sub_cancel, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hy.ne')]
      rw [e1, e2] at h2
      push_cast
      simpa using (by linarith : 0 ≤ x ^ (p + 1) - (p + 1) * x * y ^ p + p * y ^ (p + 1))

/-- **Tangent-line inequality for an even power on the whole line:**
`x ^ p - p x y ^ (p - 1) + (p - 1) y ^ p ≥ 0` for every `x, y` if `p` is even. -/
theorem zero_le_pow_sub_mul_pow_pred_add_of_even {x y : 𝕜} {p : ℕ} (hp : Even p) :
    0 ≤ x ^ p - p * x * y ^ (p - 1) + (p - 1) * y ^ p := by
  have h := zero_le_pow_sub_mul_pow_pred_add (abs_nonneg x) (abs_nonneg y) p
  rw [hp.pow_abs, hp.pow_abs] at h
  rcases p with _ | p
  · simp
  · have hq : x * y ^ p ≤ |x| * |y| ^ p := by
      calc x * y ^ p ≤ |x * y ^ p| := le_abs_self _
        _ = |x| * |y| ^ p := by rw [abs_mul, abs_pow]
    have h3 := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := 𝕜) (p + 1))
    simp only [Nat.add_sub_cancel] at h ⊢
    push_cast at h h3 ⊢
    linarith
