/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Analysis.SpecialFunctions.Erf.Series
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The series of the Gaussian distribution function, with an error bound

With `φ` and `Φ` the density and the distribution function of the standard Gaussian law,
`Φ x = 1 / 2 + φ x * ∑ₙ x ^ (2 n + 1) / (2 n + 1)‼`. All terms have the sign of `x`, so the series
can be evaluated without cancellation. As soon as `2 x² ≤ 2 n + 3` every further term is at most
half of the one before it, and the error of the partial sum is at most twice the first omitted term.

## Main results

* `hasSum_cdf_gaussianReal_sub_half`: the series.
* `norm_sum_range_sub_le_two_mul`: the remainder of a series whose terms are eventually halved.
* `abs_cdf_gaussianReal_sub_sum_le`: the error bound for the partial sums.
-/

public section

open MeasureTheory Real Finset
open scoped Nat

/-- If, from the index `n` on, every term of a series is at most half as large as the one before
it, then the `n`-th partial sum is within twice the size of the term `n` of the sum. -/
theorem norm_sum_range_sub_le_two_mul {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} {a : E}
    (hf : HasSum f a) {n : ℕ} (h : ∀ k, n ≤ k → ‖f (k + 1)‖ ≤ ‖f k‖ / 2) :
    ‖∑ k ∈ range n, f k - a‖ ≤ 2 * ‖f n‖ := by
  have hb (j : ℕ) : ‖f (j + n)‖ ≤ ‖f n‖ * (1 / 2) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [add_right_comm, pow_succ]
      linarith [h (j + n) (Nat.le_add_left n j)]
  have h2 := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) hb
    ((hasSum_nat_add_iff' n).2 hf) 0
  simp only [range_zero, sum_empty, zero_sub, norm_neg, pow_zero, mul_one] at h2
  rw [norm_sub_rev]
  exact h2.trans (by norm_num; linarith)

namespace ProbabilityTheory

/-- **The series of the Gaussian distribution function:**
`Φ x - 1 / 2 = φ x * ∑ₙ x ^ (2 n + 1) / (2 n + 1)‼`. -/
theorem hasSum_cdf_gaussianReal_sub_half (x : ℝ) :
    HasSum (fun n : ℕ => gaussianPDFReal 0 1 x * (x ^ (2 * n + 1) / (2 * n + 1)‼))
      (cdf (gaussianReal 0 1) x - 1 / 2) := by
  have h := (TauCeti.Real.hasSum_exp_sq_mul_erf (x / √2)).mul_left (rexp (-(x / √2) ^ 2) / 2)
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  convert h using 1
  · ext n
    have h3 : √2 ^ (2 * n + 1) = 2 ^ n * √2 := by rw [pow_succ, pow_mul, h2]
    simp only [gaussianPDFReal_def, div_pow, h2, h3, NNReal.coe_one, sub_zero, mul_one,
      sqrt_mul zero_le_two, neg_div]
    have : (0 : ℝ) < √2 := by positivity
    have : (0 : ℝ) < √π := by positivity
    have : (0 : ℝ) < (2 * n + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    field_simp
  · rw [TauCeti.Probability.cdf_gaussianReal_zero_one, ← mul_assoc, div_mul_eq_mul_div,
      ← exp_add, neg_add_cancel, exp_zero]
    ring

/-- **The error of the partial sums of the Gaussian distribution function.** If `2 x² ≤ 2 n + 3`,
the sum of the first `n` terms is within twice the term `n` of `Φ x - 1 / 2`. -/
theorem abs_cdf_gaussianReal_sub_sum_le {x : ℝ} {n : ℕ} (h : 2 * x ^ 2 ≤ 2 * n + 3) :
    |cdf (gaussianReal 0 1) x -
        (1 / 2 + gaussianPDFReal 0 1 x * ∑ k ∈ range n, x ^ (2 * k + 1) / (2 * k + 1)‼)| ≤
      gaussianPDFReal 0 1 x * (2 * |x ^ (2 * n + 1) / (2 * n + 1)‼|) := by
  have hφ := gaussianPDFReal_nonneg 0 1 x
  have key := norm_sum_range_sub_le_two_mul (hasSum_cdf_gaussianReal_sub_half x) (n := n)
    fun k hk => by
      have hd : (0 : ℝ) < (2 * k + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
      have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
      have e : x ^ (2 * (k + 1) + 1) / (2 * (k + 1) + 1)‼ =
          x ^ (2 * k + 1) / (2 * k + 1)‼ * (x ^ 2 / (2 * k + 3)) := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, Nat.doubleFactorial_add_two]
        push_cast
        field_simp
        ring
      rw [e, ← mul_assoc, norm_mul _ (x ^ 2 / _), div_eq_mul_one_div ‖_‖]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) two_pos]
      linarith
  rw [← mul_sum, norm_mul, Real.norm_of_nonneg hφ, norm_eq_abs, norm_eq_abs, abs_sub_comm] at key
  rw [← sub_sub]
  linarith

end ProbabilityTheory
