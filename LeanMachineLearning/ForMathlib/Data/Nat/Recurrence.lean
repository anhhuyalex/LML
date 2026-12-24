/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Zero propagation in two-step recurrences, and bounds for affine recurrences

Odd terms of `a (n+2) = c n * a n` vanish when `a 1 = 0`. No condition on the coefficients
is needed beyond multiplication by zero vanishing.

A real sequence with `A (n + 1) = a + c * A n`, `A 0 = a ≥ 0` and `c ≥ 0` stays above `a`, and below
`2 a` if `c ≤ 1 / 2`.
-/

@[expose] public section

namespace Nat

/-- The odd terms of a homogeneous two-step multiplicative recurrence vanish if `a 1 = 0`. -/
theorem eq_zero_of_odd_of_two_step_mul {K : Type*} [MulZeroClass K] {a c : ℕ → K}
    (ha1 : a 1 = 0) (ha : ∀ k, a (k + 2) = c k * a k) {k : ℕ} (hk : Odd k) : a k = 0 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simpa using ha1
  | succ m ih => rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, ha, ih, mul_zero]

end Nat

namespace Real

/-- An affine recursion with nonnegative coefficient stays above its nonnegative initial value, and
so is nonnegative. It is used for the sequence of Talagrand (6.64). -/
theorem le_of_succ_eq_add_mul {A : ℕ → ℝ} {A₀ q : ℝ} (hq : 0 ≤ q) (hA₀ : 0 ≤ A₀)
    (h0 : A 0 = A₀) (hA : ∀ n, A (n + 1) = A₀ + q * A n) (n : ℕ) : A₀ ≤ A n := by
  induction n with
  | zero => exact h0.ge
  | succ n ih => rw [hA]; nlinarith [mul_nonneg hq (hA₀.trans ih)]

/-- An affine recursion with nonnegative coefficient at most `1/2` stays below twice its
nonnegative initial value. -/
theorem le_two_mul_of_succ_eq_add_mul {A : ℕ → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 2) (hzero : A 0 = a) (hsucc : ∀ n, A (n + 1) = a + c * A n) :
    ∀ n, A n ≤ 2 * a := by
  intro n
  induction n with
  | zero => rw [hzero]; linarith
  | succ n ih =>
    rw [hsucc]
    nlinarith [mul_le_mul_of_nonneg_left ih hc, mul_le_mul_of_nonneg_right hc' ha]

end Real
