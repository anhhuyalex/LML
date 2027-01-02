/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Central moments of a real Gaussian in factorial form

For `X ∼ 𝒩(m, v)` Tau Ceti proves `𝔼 (X - m)^(2n) = vⁿ (2n - 1)‼` and that the odd central moments
vanish (`TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal`,
`TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal`).

## Main results

* `ProbabilityTheory.integral_sub_pow_two_mul_gaussianReal_eq_factorial_div`: the even central
  moments in the form `(2n)! / (2ⁿ n!) vⁿ` used by the Wick calculus and Hanen's theorem.
* `ProbabilityTheory.integral_pow_six_gaussianReal_zero_one`: the sixth moment of a standard normal
  variable.
* `ProbabilityTheory.sqrt_div_eight_le_lpNorm_gaussianReal`: `‖g‖_q ≥ √(q / 8)` for `q ≥ 2`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-- The even central moments of a real Gaussian in factorial form:
`𝔼 (X - m)^(2n) = (2n)! / (2ⁿ n!) vⁿ`. -/
theorem integral_sub_pow_two_mul_gaussianReal_eq_factorial_div (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x, (x - m) ^ (2 * n) ∂gaussianReal m v =
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) * (v : ℝ) ^ n := by
  rw [TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal, mul_comm]
  congr 1
  rcases n with _ | n
  · simp
  · have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      Nat.doubleFactorial_two_mul]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    push_cast
    field_simp

/-- The sixth moment of a standard normal variable is `15`. -/
theorem integral_pow_six_gaussianReal_zero_one : ∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15 := by
  have h := integral_sub_pow_two_mul_gaussianReal_eq_factorial_div 0 1 3
  norm_num [Nat.factorial] at h
  exact h

/-- **A lower bound for the moments of a standard normal variable** of the right order:
`‖g‖_q ≥ √(q / 8)` for all real `q ≥ 2`. -/
theorem sqrt_div_eight_le_lpNorm_gaussianReal {q : ℝ} (hq : 2 ≤ q) :
    √(q / 8) ≤ lpNorm (fun x : ℝ ↦ x) (ENNReal.ofReal q) (gaussianReal 0 1) := by
  set k : ℕ := ⌊q / 2⌋₊
  have hk1 : 1 ≤ k := Nat.one_le_floor_iff _ |>.2 (by linarith)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkq : (k : ℝ) ≤ q / 2 := Nat.floor_le (by linarith)
  have hqk : q / 2 < k + 1 := Nat.lt_floor_add_one _
  have hL : MemLp (fun x : ℝ ↦ x) (ENNReal.ofReal q) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top
  have hexp : ((2 * k : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith
  refine le_trans ?_ (lpNorm_le_lpNorm_of_exponent_le hexp hL)
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) lpNorm_nonneg
    (mul_ne_zero two_ne_zero (by omega : k ≠ 0))).1 ?_
  rw [lpNorm_natCast_pow_eq_integral_norm_pow hL.aestronglyMeasurable
    (mul_ne_zero two_ne_zero (by omega)), pow_mul, Real.sq_sqrt (by linarith)]
  have h1 := integral_sub_pow_two_mul_gaussianReal_eq_factorial_div 0 1 k
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h1
  simp only [Real.norm_eq_abs, pow_mul, sq_abs]
  simp only [pow_mul] at h1
  rw [h1, le_div_iff₀ (by positivity)]
  have h2 : (k.factorial : ℝ) * (k + 1) ^ k ≤ (2 * k).factorial := by
    rw [two_mul]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial
  refine le_trans ?_ h2
  rw [← mul_assoc, ← mul_pow, mul_comm]
  gcongr
  linarith

end ProbabilityTheory
