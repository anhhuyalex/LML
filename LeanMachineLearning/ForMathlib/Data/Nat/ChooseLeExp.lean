/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The binomial coefficient is at most `(e n / j) ^ j`

* `Nat.cast_choose_le_exp_one_mul_div_pow`: for `0 < j`, `n.choose j ≤ (exp 1 * n / j) ^ j`.
* `Nat.cast_choose_le_exp_of_exp_one_mul_div_le`: if moreover `e n / j ≤ exp l` and `j l ≤ A`, then
  `n.choose j ≤ exp A`.
-/

@[expose] public section

namespace Nat

/-- **A standard bound on binomial coefficients.** For `0 < j`, `n.choose j ≤ (e n / j) ^ j`. -/
theorem cast_choose_le_exp_one_mul_div_pow (n : ℕ) {j : ℕ} (hj : 0 < j) :
    (n.choose j : ℝ) ≤ (Real.exp 1 * n / j) ^ j := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have h1 := Nat.choose_le_pow_div (α := ℝ) j n
  have h2 := Real.pow_div_factorial_le_exp (j : ℝ) hj'.le j
  have hf : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos j)
  have hexp : Real.exp (j : ℝ) = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp, div_le_iff₀ hf] at h2
  calc (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := h1
    _ ≤ (n : ℝ) ^ j * Real.exp 1 ^ j / (j : ℝ) ^ j := by
        rw [div_le_div_iff₀ hf (by positivity)]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ j)
        nlinarith
    _ = (Real.exp 1 * n / j) ^ j := by rw [div_pow, mul_pow]; ring

/-- If `e n / j ≤ exp l` and `j l ≤ A`, then `n.choose j ≤ exp A`. -/
theorem cast_choose_le_exp_of_exp_one_mul_div_le (n : ℕ) {j : ℕ} (hj : 0 < j) {l A : ℝ}
    (h : Real.exp 1 * n / j ≤ Real.exp l) (hjl : (j : ℝ) * l ≤ A) :
    (n.choose j : ℝ) ≤ Real.exp A :=
  calc (n.choose j : ℝ) ≤ (Real.exp 1 * n / j) ^ j := cast_choose_le_exp_one_mul_div_pow n hj
    _ ≤ Real.exp l ^ j := pow_le_pow_left₀ (by positivity) h j
    _ = Real.exp (j * l) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp A := Real.exp_le_exp.2 hjl

end Nat
