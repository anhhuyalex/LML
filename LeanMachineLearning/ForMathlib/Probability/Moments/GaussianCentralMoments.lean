/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Central moments of a real Gaussian

For `X ∼ 𝒩(m, v)` the even central moments are `𝔼 (X - m)^(2n) = vⁿ (2n - 1)‼`
(`integral_sub_pow_two_mul_gaussianReal`) and the odd ones vanish
(`integral_sub_pow_two_mul_add_one_gaussianReal`).  The statements are TauCeti's
(`TauCeti/Probability/Distributions/Gaussian/Moments.lean`, commit 5bbd0c67); the proof is
different and much shorter: Stein's recursion `𝔼 g^(k+2) = v (k + 1) 𝔼 g^k`
(`integral_pow_add_two_gaussianReal_zero` in `GaussianStein.lean`) for the centered law, then a
shift of the mean.  It needs neither the Gamma function nor the chi distribution that TauCeti's
proof uses.  The factorial form `(2n)! / (2ⁿ n!)`, used by the Wick calculus and Hanen's theorem,
is `integral_sub_pow_two_mul_gaussianReal_eq_factorial_div`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Nat

namespace ProbabilityTheory

/-- The raw moments of a centered real Gaussian: `𝔼 g^(2n+1) = 0` and
`𝔼 g^(2n) = vⁿ (2n - 1)‼`, as one statement by induction on the Stein recursion. -/
private theorem integral_odd_and_even_pow_gaussianReal_zero (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂gaussianReal 0 v = 0 ∧
      ∫ x, x ^ (2 * n) ∂gaussianReal 0 v = (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring,
        integral_pow_add_two_gaussianReal_zero, ih.1, mul_zero]
    · rw [show 2 * (n + 1) = (2 * n) + 2 by ring, integral_pow_add_two_gaussianReal_zero, ih.2,
        show 2 * n + 2 - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
      push_cast
      ring

/-- Centering a Gaussian: `𝔼 (X - m)^k = 𝔼 g^k` for `X ∼ 𝒩(m, v)` and `g ∼ 𝒩(0, v)`. -/
private theorem integral_sub_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x, (x - m) ^ k ∂gaussianReal m v = ∫ x, x ^ k ∂gaussianReal 0 v := by
  have h := gaussianReal_map_sub_const (μ := m) (v := v) m
  rw [sub_self] at h
  rw [← h, integral_map (by fun_prop) (by fun_prop)]

/-- The integral of the `2n`-th power about the mean of a real Gaussian is `vⁿ (2n - 1)‼`.

Statement adapted from TauCeti (`TauCeti/Probability/Distributions/Gaussian/Moments.lean`,
`integral_sub_pow_two_mul_gaussianReal`, commit 5bbd0c67). -/
theorem integral_sub_pow_two_mul_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x, (x - m) ^ (2 * n) ∂gaussianReal m v = (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ := by
  rw [integral_sub_pow_gaussianReal, (integral_odd_and_even_pow_gaussianReal_zero v n).2]

/-- Every odd power about the mean integrates to zero under a real Gaussian law.

Statement adapted from TauCeti (`TauCeti/Probability/Distributions/Gaussian/Moments.lean`,
`integral_sub_pow_two_mul_add_one_gaussianReal`, commit 5bbd0c67). -/
theorem integral_sub_pow_two_mul_add_one_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x, (x - m) ^ (2 * n + 1) ∂gaussianReal m v = 0 := by
  rw [integral_sub_pow_gaussianReal, (integral_odd_and_even_pow_gaussianReal_zero v n).1]

/-- The even central moments of a real Gaussian in factorial form:
`𝔼 (X - m)^(2n) = (2n)! / (2ⁿ n!) vⁿ`. -/
theorem integral_sub_pow_two_mul_gaussianReal_eq_factorial_div (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x, (x - m) ^ (2 * n) ∂gaussianReal m v =
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) * (v : ℝ) ^ n := by
  rw [integral_sub_pow_two_mul_gaussianReal, mul_comm]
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
