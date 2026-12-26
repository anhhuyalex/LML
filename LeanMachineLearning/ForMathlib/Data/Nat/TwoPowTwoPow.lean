/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numbering families of doubly exponential size

A family with `2 ^ 2 ^ n` members at every level `n` can be numbered by a single sequence: the
member `i < 2 ^ 2 ^ n` of the level `n` gets the number `2 ^ 2 ^ n + i`. The logarithm of this
number is of the order `2 ^ n`. This is the numbering behind the admissible partitions of generic
chaining.

## Main results

* `Nat.two_pow_two_pow_add_inj`: different members have different numbers.
* `Real.sqrt_log_two_pow_two_pow_add_le`: the size of the numbers.
-/

public section

/-- The number `2 ^ 2 ^ n + i`, for `i < 2 ^ 2 ^ n`, determines both `n` and `i`. -/
theorem Nat.two_pow_two_pow_add_inj {n n' i i' : ℕ} (hi : i < 2 ^ 2 ^ n) (hi' : i' < 2 ^ 2 ^ n')
    (h : 2 ^ 2 ^ n + i = 2 ^ 2 ^ n' + i') : n = n' ∧ i = i' := by
  have key {n n' i i' : ℕ} (hi : i < 2 ^ 2 ^ n) (h : 2 ^ 2 ^ n + i = 2 ^ 2 ^ n' + i') : n' ≤ n := by
    by_contra hn
    have h1 : 2 ^ n + 1 ≤ 2 ^ n' := by
      have : 2 ^ (n + 1) ≤ 2 ^ n' := Nat.pow_le_pow_right two_pos (not_le.1 hn)
      have : 0 < 2 ^ n := by positivity
      rw [pow_succ] at *
      omega
    have h2 : 2 ^ (2 ^ n + 1) ≤ 2 ^ 2 ^ n' := Nat.pow_le_pow_right two_pos h1
    rw [pow_succ] at h2
    omega
  obtain rfl := (key hi' h.symm).antisymm (key hi h)
  exact ⟨rfl, by omega⟩

/-- The square root of the logarithm of the number `2 ^ 2 ^ n + i`, for `i < 2 ^ 2 ^ n`, is of the
order `√(2 ^ n)`. -/
theorem Real.sqrt_log_two_pow_two_pow_add_le {n i : ℕ} (hi : i < 2 ^ 2 ^ n) :
    √(Real.log ((2 ^ 2 ^ n + i + 2 : ℕ) : ℝ)) ≤ 3 / 2 * √(2 ^ n) := by
  have h1 : 2 ^ 2 ^ n + i + 2 ≤ 2 ^ (2 ^ n + 2) := by
    have : 2 ≤ 2 ^ 2 ^ n := Nat.le_self_pow (by positivity) 2
    rw [pow_add]
    omega
  have h2 : Real.log ((2 ^ 2 ^ n + i + 2 : ℕ) : ℝ) ≤ (2 ^ n + 2) * Real.log 2 := by
    refine (Real.log_le_log (by positivity) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [Real.log_two_lt_d9]

end
