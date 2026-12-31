/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Moments.ProductCovariance
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The variance of a Gaussian polynomial with nonnegative coefficients

A nonconstant monomial in independent standard Gaussian variables has variance at least `1`. Since
monomials have nonnegative covariances, the variance of a combination of monomials with nonnegative
coefficients is at least the sum of the squares of the coefficients of the nonconstant ones.

## Main results

* `ProbabilityTheory.one_le_variance_pow_gaussianReal`: `Var g ^ m ≥ 1` for `m ≠ 0`.
* `ProbabilityTheory.one_le_variance_prod_pow_pi_gaussianReal`: the same for a monomial.
* `ProbabilityTheory.sum_sq_le_variance_sum_mul_prod_pow_pi_gaussianReal`: the lower bound for
  combinations of monomials.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 9.27 and the proof of Proposition 9.25.
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

private lemma memLp_pow_gaussianReal (n : ℕ) : MemLp (fun x : ℝ => x ^ n) 2 (gaussianReal 0 1) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  simpa only [← pow_mul] using TauCeti.integrable_pow_gaussianReal 0 1 (n * 2)

/-- The moments `a n` of a standard Gaussian variable satisfy `a m ^ 2 + 1 ≤ a (2 m)` if `m ≠ 0`. -/
private lemma integral_pow_sq_add_one_le (m : ℕ) :
    (∫ x, x ^ (m + 1) ∂gaussianReal 0 1) ^ 2 + 1 ≤ ∫ x, x ^ (2 * (m + 1)) ∂gaussianReal 0 1 := by
  have h0 : ∫ x : ℝ, x ^ 0 ∂gaussianReal 0 1 = 1 := by simp
  have h2 := integral_pow_add_two_gaussianReal 0
  induction m using Nat.twoStepInduction with
  | zero => simp_all
  | one =>
    have h4 := integral_pow_add_two_gaussianReal 2
    simp only [Nat.reduceAdd, zero_add] at h2 h4
    simp only [Nat.reduceAdd, Nat.reduceMul]
    rw [h4, h2, h0]
    norm_num
  | more m ih _ =>
    rw [show 2 * (m + 2 + 1) = 2 * (m + 1) + 2 + 2 by ring, integral_pow_add_two_gaussianReal,
      integral_pow_add_two_gaussianReal, integral_pow_add_two_gaussianReal]
    push_cast
    set a := ∫ x : ℝ, x ^ (m + 1) ∂gaussianReal 0 1
    set b := ∫ x : ℝ, x ^ (2 * (m + 1)) ∂gaussianReal 0 1
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hb : 1 ≤ b := (le_add_of_nonneg_left (sq_nonneg a)).trans ih
    have h1 := mul_le_mul_of_nonneg_left ih (sq_nonneg ((m : ℝ) + 1 + 1))
    have h5 : ((m : ℝ) + 1 + 1) ^ 2 * b ≤
        (2 * (m + 1) + 2 + 1) * ((2 * (m + 1) + 1) * b) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hb)
      nlinarith only [hm]
    have h6 : 1 ≤ ((m : ℝ) + 1 + 1) ^ 2 := one_le_pow₀ (by linarith only [hm])
    linarith only [h1, h5, h6]

/-- A nonconstant power of a standard Gaussian variable has variance at least `1`. -/
theorem one_le_variance_pow_gaussianReal {m : ℕ} (hm : m ≠ 0) :
    1 ≤ Var[fun x => x ^ m; gaussianReal 0 1] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h := integral_pow_sq_add_one_le m
  rw [variance_eq_sub (memLp_pow_gaussianReal _)]
  simp only [Pi.pow_apply, ← pow_mul, Nat.succ_eq_add_one, mul_comm (m + 1) 2]
  linarith only [h]

variable {ι : Type*} [Fintype ι]

/-- A nonconstant monomial in independent standard Gaussian variables has variance at least `1`. -/
theorem one_le_variance_prod_pow_pi_gaussianReal {m : ι → ℕ} (hm : m ≠ 0) :
    1 ≤ Var[fun x : ι → ℝ => ∏ i, x i ^ m i; Measure.pi fun _ => gaussianReal 0 1] := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
  refine le_trans ?_ (variance_mul_prod_integral_sq_le_variance_prod_eval_pi
    (fun i => memLp_pow_gaussianReal (m i)) i)
  refine one_le_mul_of_one_le_of_one_le (one_le_variance_pow_gaussianReal hi)
    (one_le_prod₀ fun j _ => ?_)
  rcases eq_or_ne (m j) 0 with hj | hj
  · simp [hj]
  · have h := one_le_variance_pow_gaussianReal hj
    rw [variance_eq_sub (memLp_pow_gaussianReal _)] at h
    exact h.trans (sub_le_self _ (sq_nonneg _))

/-- **The variance of a Gaussian polynomial with nonnegative coefficients** is at least the sum of
the squares of the coefficients of its nonconstant monomials. The monomials `m a` need not be
distinct. -/
theorem sum_sq_le_variance_sum_mul_prod_pow_pi_gaussianReal {κ : Type*} {s : Finset κ} {c : κ → ℝ}
    (hc : ∀ a ∈ s, 0 ≤ c a) (m : κ → ι → ℕ) :
    ∑ a ∈ s with m a ≠ 0, c a ^ 2 ≤
      Var[fun x : ι → ℝ => ∑ a ∈ s, c a * ∏ i, x i ^ m a i;
        Measure.pi fun _ => gaussianReal 0 1] := by
  refine le_trans ?_ (sum_sq_mul_variance_le_variance_sum
    (fun a _ => memLp_two_prod_eval_pi fun i => memLp_pow_gaussianReal (m a i)) hc
    fun a _ b _ => covariance_prod_pow_pi_nonneg (fun _ => memLp_pow_gaussianReal) (m a) (m b))
  rw [sum_filter]
  refine sum_le_sum fun a _ => ?_
  split_ifs with h
  · exact le_mul_of_one_le_right (sq_nonneg _) (one_le_variance_prod_pow_pi_gaussianReal h)
  · exact mul_nonneg (sq_nonneg _) (variance_nonneg _ _)

end ProbabilityTheory
