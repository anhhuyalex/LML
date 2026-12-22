/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Central moments of a real Gaussian in factorial form

For `X ∼ 𝒩(m, v)` Tau Ceti proves `𝔼 (X - m)^(2n) = vⁿ (2n - 1)‼` and that the odd central moments
vanish (`TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal`,
`TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal`).

## Main results

* `ProbabilityTheory.integral_sub_pow_two_mul_gaussianReal_eq_factorial_div`: the even central
  moments in the form `(2n)! / (2ⁿ n!) vⁿ` used by the Wick calculus and Hanen's theorem.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Nat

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

end ProbabilityTheory
