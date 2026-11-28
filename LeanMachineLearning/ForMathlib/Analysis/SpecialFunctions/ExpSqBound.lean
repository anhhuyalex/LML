/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Elementary bounds used for Gaussian-type tails

* `Real.pow_two_mul_le_factorial_mul_exp_sq_div`: even powers against `exp (x² / K)`.
* `inv_lt_of_div_le_of_one_lt`: an inverse bound from `c / a ≤ K` with `1 < c`.
-/

@[expose] public section

/-- `x ^ (2 n) ≤ n! K ^ n exp (x² / K)` for `K > 0`. -/
theorem Real.pow_two_mul_le_factorial_mul_exp_sq_div (x : ℝ) {K : ℝ} (hK : 0 < K) (n : ℕ) :
    x ^ (2 * n) ≤ n.factorial * K ^ n * Real.exp (x ^ 2 / K) := by
  have h := Real.pow_div_factorial_le_exp (x ^ 2 / K) (by positivity) n
  rw [div_pow, div_div, div_le_iff₀ (by positivity), ← pow_mul] at h
  exact h.trans_eq (by ring)

/-- If `c / a ≤ K` with `1 < c` and `0 < a ≤ b`, then `K⁻¹ < b`. -/
theorem inv_lt_of_div_le_of_one_lt {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {a b c K : 𝕜} (ha : 0 < a) (hab : a ≤ b) (hc : 1 < c)
    (hK : c / a ≤ K) : K⁻¹ < b := by
  have hb := ha.trans_le hab
  have h : b⁻¹ < K := by
    refine lt_of_lt_of_le ?_ ((div_le_div_of_nonneg_left (zero_le_one.trans hc.le) ha hab).trans hK)
    rw [inv_eq_one_div]
    exact div_lt_div_of_pos_right hc hb
  exact inv_lt_of_inv_lt₀ hb h
