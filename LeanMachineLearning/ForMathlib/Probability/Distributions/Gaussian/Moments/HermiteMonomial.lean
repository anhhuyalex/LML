/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.HermiteCorrelation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.KernelLeftDerivative
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussPolynomial
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Mixed even moments of correlated Gaussians

`E [Heₙ(Z) Zᵐ] = m (m - 1) ⋯ (m - n + 1) E Z^{m-n}`, and hence, by Mehler's formula, for standard
Gaussians with correlation `ρ`
`E [U^{2a} V^{2b}] = (2a - 1)‼ (2b - 1)‼ ₂F₁(-a, -b; 1/2; ρ²)`.
The cases `a = b` and `a = b + 1` are Eqs. (J.191)–(J.192) of J. Zavatone-Veth, *Statistical
mechanics of Bayesian inference and learning in neural networks* (2024).

## Main results

* `ProbabilityTheory.integral_hermite_mul_pow_gaussianReal`
* `ProbabilityTheory.integral_pow_two_mul_mul_pow_two_mul_correlated`
-/

public section

open MeasureTheory Polynomial
open scoped Nat

namespace ProbabilityTheory

private lemma memLp_pow_gaussianReal (k : ℕ) :
    MemLp (fun z : ℝ => z ^ k) 2 (gaussianReal 0 1) := by
  simpa only [eval_pow, eval_X] using
    TauCeti.memLp_eval_gaussianReal 0 1 (X ^ k) (p := 2) ENNReal.ofNat_ne_top

/-- **The Hermite coefficients of a monomial**:
`E [Heₙ(Z) Zᵐ] = m.descFactorial n * E Z^{m-n}`. -/
theorem integral_hermite_mul_pow_gaussianReal (n m : ℕ) :
    ∫ z, aeval z (hermite n) * z ^ m ∂gaussianReal 0 1
      = m.descFactorial n * ∫ z, z ^ (m - n) ∂gaussianReal 0 1 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun z : ℝ => z ^ m) = fun z : ℝ => (m : ℝ) * z ^ (m - 1) := by
      ext z; simp
    have hl : LocallyLipschitz fun z : ℝ => z ^ m :=
      (contDiff_fun_id.pow m : ContDiff ℝ 1 fun z : ℝ => z ^ m).locallyLipschitz
    rw [integral_hermite_succ_mul_gaussianReal (f := fun z : ℝ => z ^ m) hl
      (memLp_pow_gaussianReal m)
      (by rw [hd]; exact (memLp_pow_gaussianReal (m - 1)).const_mul _), hd]
    simp only [mul_left_comm _ (m : ℝ)]
    rw [integral_const_mul, ih, ← mul_assoc, ← Nat.cast_mul, Nat.sub_sub, Nat.add_comm 1 n]
    congr 2
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ]

private lemma descFactorial_two_mul_mul_doubleFactorial (a j : ℕ) :
    (2 * a).descFactorial (2 * j) * (2 * (a - j) - 1)‼
      = (2 * a - 1)‼ * 2 ^ j * a.descFactorial j := by
  rcases lt_or_ge a j with h | h
  · rw [Nat.descFactorial_of_lt (by omega), Nat.descFactorial_of_lt h, zero_mul, mul_zero]
  have hfac : ∀ k : ℕ, (2 * k)! = 2 ^ k * k ! * (2 * k - 1)‼ := fun k => by
    cases k with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have h1 := Nat.factorial_mul_descFactorial (show 2 * j ≤ 2 * a by omega)
  rw [show 2 * a - 2 * j = 2 * (a - j) by omega, hfac, hfac a] at h1
  have h2 := Nat.factorial_mul_descFactorial h
  have h3 : 2 ^ a = 2 ^ (a - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel h]
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (a - j) * (a - j)! by positivity) ?_
  calc 2 ^ (a - j) * (a - j)! * ((2 * a).descFactorial (2 * j) * (2 * (a - j) - 1)‼)
      = 2 ^ (a - j) * (a - j)! * (2 * (a - j) - 1)‼ * (2 * a).descFactorial (2 * j) := by ring
    _ = 2 ^ a * a ! * (2 * a - 1)‼ := h1
    _ = 2 ^ (a - j) * (a - j)! * ((2 * a - 1)‼ * 2 ^ j * a.descFactorial j) := by
        rw [h3, ← h2]; ring

private lemma integral_hermite_two_mul_pow_two_mul (a j : ℕ) :
    ∫ z, aeval z (hermite (2 * j)) * z ^ (2 * a) ∂gaussianReal 0 1
      = (2 * a - 1)‼ * 2 ^ j * a.descFactorial j := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 (a - j)
  simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h
  rw [integral_hermite_mul_pow_gaussianReal, ← Nat.mul_sub, h]
  exact_mod_cast descFactorial_two_mul_mul_doubleFactorial a j

private lemma ascPochhammer_eval_half (j : ℕ) :
    (ascPochhammer ℝ j).eval (1 / 2) * (4 ^ j * j !) = (2 * j)! := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : (2 * (j + 1))! = (2 * j + 2) * ((2 * j + 1) * (2 * j)!) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [ascPochhammer_succ_eval, h2, Nat.factorial_succ j]
    push_cast
    linear_combination (2 * j + 1) * (2 * j + 2) * ih

/-- **Mixed even moments of correlated Gaussians**, Eqs. (J.191)–(J.192). -/
theorem integral_pow_two_mul_mul_pow_two_mul_correlated (a b : ℕ) {ρ σ : ℝ}
    (h : ρ ^ 2 + σ ^ 2 = 1) :
    ∫ p, p.1 ^ (2 * a) * (ρ * p.1 + σ * p.2) ^ (2 * b)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
      = (2 * a - 1)‼ * (2 * b - 1)‼ * ₂F₁ (-a : ℝ) (-b) (1 / 2) (ρ ^ 2) := by
  have hs := hasSum_integral_mul_gaussianReal_correlated (memLp_pow_gaussianReal (2 * a))
    (memLp_pow_gaussianReal (2 * b)) h
  have h0 : ∀ n ∉ (Finset.range (a + 1)).image (2 * ·),
      (ρ ^ n * ∫ z, aeval z (hermite n) * z ^ (2 * a) ∂gaussianReal 0 1)
        * (∫ z, aeval z (hermite n) * z ^ (2 * b) ∂gaussianReal 0 1) / n ! = 0 := fun n hn => by
    suffices ∫ z, aeval z (hermite n) * z ^ (2 * a) ∂gaussianReal 0 1 = 0 by
      rw [this, mul_zero, zero_mul, zero_div]
    rw [integral_hermite_mul_pow_gaussianReal]
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have : a < j := not_le.1 fun hj => hn (Finset.mem_image.2
        ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
      rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero, zero_mul]
    · rcases lt_or_ge (2 * a) (2 * j + 1) with h' | h'
      · rw [Nat.descFactorial_of_lt h', Nat.cast_zero, zero_mul]
      have h1 := TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal 0 1
        (a - j - 1)
      simp only [sub_zero] at h1
      rw [show 2 * a - (2 * j + 1) = 2 * (a - j - 1) + 1 by omega, h1, mul_zero]
  rw [hs.unique (hasSum_sum_of_ne_finset_zero h0),
    Finset.sum_image fun _ _ _ _ hij => by simpa using hij,
    ← TauCeti.ordinaryHypergeometricPolynomial_eval_eq_ordinaryHypergeometric,
    TauCeti.ordinaryHypergeometricPolynomial_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_hermite_two_mul_pow_two_mul, integral_hermite_two_mul_pow_two_mul]
  simp only [eval_mul, eval_C, eval_pow, eval_X, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hh := ascPochhammer_eval_half j
  have hp : (ascPochhammer ℝ j).eval (1 / 2) ≠ 0 :=
    (ascPochhammer_pos j (1 / 2 : ℝ) (by norm_num)).ne'
  have h2j : ((2 * j)! : ℝ) ≠ 0 := by positivity
  rw [← hh] at h2j ⊢
  field_simp
  rw [pow_mul]
  ring_nf
  rw [show (4 : ℝ) ^ j = 2 ^ (j * 2) by rw [mul_comm, pow_mul]; norm_num]
  rw [show ((-1 : ℝ)) ^ (j * 2) = 1 by rw [mul_comm, pow_mul, neg_one_sq, one_pow]]
  ring

end ProbabilityTheory
