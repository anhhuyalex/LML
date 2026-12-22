/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bertrand series and a summable weight with infinite entropy

`∑ 1 / (n log² n)` converges and `∑ 1 / (n log n)` diverges, by Cauchy condensation. Hence the
weights `w n = 1 / (n log² n)` have finite total mass, while `∑ w n |log (w n)|` diverges: a
probability proportional to `w` has infinite entropy.

## Main results

* `Real.summable_one_div_mul_log_sq`, `Real.not_summable_one_div_mul_log`
* `Real.summable_weight_and_not_summable_mul_abs_log`

## References

* W. Rudin, *Principles of Mathematical Analysis*, Theorems 3.27--3.29.
-/

@[expose] public section

open Filter

namespace Real

/-- Condensation for `n ↦ 1 / (n logᵏ n)`: the sum over `n ≥ 2` converges exactly when the
harmonic-type series `∑ 1 / jᵏ` does. -/
theorem summable_one_div_mul_log_pow_iff (k : ℕ) :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) * log (n + 2) ^ k)) ↔
      Summable fun j : ℕ => 1 / (j : ℝ) ^ k := by
  set g : ℕ → ℝ := fun n => 1 / (((max n 2 : ℕ) : ℝ) * log ((max n 2 : ℕ) : ℝ) ^ k) with hg
  have h2 (n : ℕ) : (2 : ℝ) ≤ ((max n 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right n 2
  have hlog (n : ℕ) : 0 < log ((max n 2 : ℕ) : ℝ) := log_pos (by linarith [h2 n])
  have hpos (n : ℕ) : 0 < ((max n 2 : ℕ) : ℝ) * log ((max n 2 : ℕ) : ℝ) ^ k :=
    mul_pos (by linarith [h2 n]) (pow_pos (hlog n) k)
  have hmono : ∀ ⦃m n⦄, 0 < m → m ≤ n → g n ≤ g m := fun m n _ hmn => by
    have h : ((max m 2 : ℕ) : ℝ) ≤ ((max n 2 : ℕ) : ℝ) := by
      exact_mod_cast max_le_max_right 2 hmn
    refine one_div_le_one_div_of_le (hpos m) (mul_le_mul h
      (pow_le_pow_left₀ (hlog m).le (log_le_log (by linarith [h2 m]) h) k)
      (pow_nonneg (hlog m).le k) (by linarith [h2 n]))
  have hshift : Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) * log (n + 2) ^ k)) ↔ Summable g := by
    rw [← summable_nat_add_iff (f := g) 2]
    refine summable_congr fun n => ?_
    simp [hg]
  have hcond : (fun j : ℕ => (2 : ℝ) ^ j * g (2 ^ j)) =ᶠ[atTop]
      fun j : ℕ => (log 2 ^ k)⁻¹ * (1 / (j : ℝ) ^ k) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hmax : max (2 ^ j) 2 = 2 ^ j := max_eq_left (le_self_pow₀ one_le_two (by omega))
    simp only [hg, hmax, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_pow]
    field_simp
  rw [hshift, ← summable_condensed_iff_of_nonneg (fun n => (one_div_pos.2 (hpos n)).le) hmono,
    summable_congr_atTop hcond, summable_mul_left_iff (inv_ne_zero (pow_ne_zero k
      (log_pos one_lt_two).ne'))]

/-- `∑ 1 / (n log² n)` converges. -/
theorem summable_one_div_mul_log_sq :
    Summable fun n : ℕ => 1 / (((n : ℝ) + 2) * log (n + 2) ^ 2) :=
  (summable_one_div_mul_log_pow_iff 2).2 (summable_one_div_nat_pow.2 one_lt_two)

/-- `∑ 1 / (n log n)` diverges. -/
theorem not_summable_one_div_mul_log :
    ¬Summable fun n : ℕ => 1 / (((n : ℝ) + 2) * log (n + 2)) := by
  have h := (summable_one_div_mul_log_pow_iff 1).not.2
    (by simpa [one_div] using not_summable_natCast_inv)
  simpa only [pow_one] using h

/-- **Finite mass, infinite entropy.** The weights `w n = 1 / (n log² n)`, `n ≥ 2`, are summable,
but `∑ w n |log (w n)|` diverges. -/
theorem summable_weight_and_not_summable_mul_abs_log :
    let w : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 2) * log (n + 2) ^ 2)
    Summable w ∧ ¬Summable fun n => w n * |log (w n)| := by
  intro w
  refine ⟨summable_one_div_mul_log_sq, fun h => not_summable_one_div_mul_log ?_⟩
  rw [← summable_nat_add_iff 1] at h ⊢
  refine h.of_nonneg_of_le (fun n => ?_) fun n => ?_
  · exact one_div_nonneg.2 (mul_nonneg (by positivity) (log_nonneg (by
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)))
  set x : ℝ := ((n + 1 : ℕ) : ℝ) + 2 with hx
  have hx3 : (3 : ℝ) ≤ x := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    rw [hx]
    push_cast
    linarith
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ log x := by
    rw [le_log_iff_exp_le hx0]
    exact (le_of_lt exp_one_lt_three).trans hx3
  have hL0 : 0 < log x := by linarith
  have hlogw : log x ≤ |log (1 / (x * log x ^ 2))| := by
    rw [one_div, log_inv, abs_neg, log_mul hx0.ne' (pow_ne_zero 2 hL0.ne'), log_pow]
    refine le_trans ?_ (le_abs_self _)
    have := log_nonneg hL
    push_cast
    linarith
  change 1 / (x * log x) ≤ 1 / (x * log x ^ 2) * |log (1 / (x * log x ^ 2))|
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hlogw (by positivity))
  field_simp

end Real
