/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.SingleSignChange
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChuVandermonde
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussPolynomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The magnification factor of monomial networks

For the activation `x ^ q / √(2q - 1)‼` the first finite width correction to the volume element of
a Bayesian shallow network is governed by
`χ(x) = (d + 4q - 2) ₂F₁(1 - q, -q; 1/2; x) - 2 (q - 1) ₂F₁(-q, -q; 1/2; x)`, `x = ρ²`,
where `ρ` is the cosine of the angle to the training point. This is Eq. (J.193) of
J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), Appendix J.5.2.

The thesis concludes that `χ` increases on `[0, 1]` because the two hypergeometric polynomials have
positive coefficients; this does not follow for a difference. We prove it: the coefficients of `χ'`
change sign once, and `χ'(1) > 0` by Chu–Vandermonde.

## Main results

* `strictMonoOn_monomialMagnification`: `χ` is strictly increasing on `[0, 1]` for `q ≥ 2`.
* `le_monomialMagnification`: `d + 2q ≤ χ` on `[0, 1]`; in particular `χ > d`.
* `monomialMagnification_one`: Eq. (J.197).
-/

public section

open Polynomial Set TauCeti
open scoped Nat

namespace LearningTheory

/-- `(1 - q)ₖ` in terms of `(-q)ₖ`, at the level of hypergeometric coefficients. -/
private lemma coefficient_one_sub {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    ordinaryHypergeometricCoefficient (1 - q) (-q) (1 / 2 : ℝ) k
      = (q - k) / q * ordinaryHypergeometricCoefficient (-q) (-q) (1 / 2 : ℝ) k := by
  have h : -q * (ascPochhammer ℝ k).eval (1 - q) = (ascPochhammer ℝ k).eval (-q) * (-q + k) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left]
    simp [eval_comp, show -q + 1 = 1 - q by ring]
  have e : (ascPochhammer ℝ k).eval (1 - q) = (q - k) / q * (ascPochhammer ℝ k).eval (-q) := by
    field_simp
    linear_combination -h
  simp only [ordinaryHypergeometricCoefficient, e]
  ring

private lemma coefficient_self_nonneg (q : ℝ) (k : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient (-q) (-q) (1 / 2 : ℝ) k := by
  have h : 0 < (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := ascPochhammer_pos k _ (by norm_num)
  have e : ordinaryHypergeometricCoefficient (-q) (-q) (1 / 2 : ℝ) k
      = (k ! : ℝ)⁻¹ * ((ascPochhammer ℝ k).eval (-q)) ^ 2
        * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ))⁻¹ := by
    simp only [ordinaryHypergeometricCoefficient]; ring
  rw [e]
  positivity

/-- `χ` as a polynomial, for `q = m + 2`. -/
private lemma exists_magnification_polynomial (d : ℝ) (m : ℕ) :
    ∃ P : ℝ[X], (∀ x : ℝ, P.eval x
        = (d + 4 * (m + 2) - 2) * ₂F₁ (-(m + 1 : ℕ) : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) x
          - 2 * (m + 1 : ℝ) * ₂F₁ (-(m + 2 : ℕ) : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) x) ∧
      P = C (d + 4 * (m + 2) - 2)
            * ordinaryHypergeometricPolynomial (m + 1) (-(m + 2 : ℕ) : ℝ) (1 / 2)
          - C (2 * (m + 1 : ℝ))
            * ordinaryHypergeometricPolynomial (m + 2) (-(m + 2 : ℕ) : ℝ) (1 / 2) :=
  ⟨_, fun x => by
    simp only [eval_sub, eval_mul, eval_C,
      ordinaryHypergeometricPolynomial_eval_eq_ordinaryHypergeometric], rfl⟩

private lemma coeff_magnification {d : ℝ} {m : ℕ} {P : ℝ[X]}
    (hP : P = C (d + 4 * (m + 2) - 2)
            * ordinaryHypergeometricPolynomial (m + 1) (-(m + 2 : ℕ) : ℝ) (1 / 2)
          - C (2 * (m + 1 : ℝ))
            * ordinaryHypergeometricPolynomial (m + 2) (-(m + 2 : ℕ) : ℝ) (1 / 2)) (k : ℕ) :
    P.coeff k = ordinaryHypergeometricCoefficient (-(m + 2 : ℕ) : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) k
      * (((m + 2) * (d + 2 * (m + 2)) - k * (d + 4 * (m + 2) - 2)) / (m + 2)) := by
  have hq : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have e : (-((m + 1 : ℕ) : ℝ)) = 1 - ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hP, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_ordinaryHypergeometricPolynomial,
    coeff_ordinaryHypergeometricPolynomial, e, coefficient_one_sub hq]
  push_cast
  field_simp
  ring

/-- `χ'(1) > 0`, by Chu–Vandermonde. -/
private lemma derivative_magnification_eval_one_pos {d : ℝ} {m : ℕ} {P : ℝ[X]}
    (hd : 2 * (m + 1) < d * (2 * m + 3))
    (hP : P = C (d + 4 * (m + 2) - 2)
            * ordinaryHypergeometricPolynomial (m + 1) (-(m + 2 : ℕ) : ℝ) (1 / 2)
          - C (2 * (m + 1 : ℝ))
            * ordinaryHypergeometricPolynomial (m + 2) (-(m + 2 : ℕ) : ℝ) (1 / 2)) :
    0 < (derivative P).eval 1 := by
  have hc : ∀ n : ℕ, (ascPochhammer ℝ n).eval (1 / 2 + 1 : ℝ) ≠ 0 := fun n =>
    (ascPochhammer_pos n _ (by norm_num)).ne'
  have hv : ∀ n : ℕ, (ordinaryHypergeometricPolynomial n (-(m + 2 : ℕ) + 1 : ℝ)
        (1 / 2 + 1)).eval 1
      = (ascPochhammer ℝ n).eval (m + 5 / 2 : ℝ) / (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
    intro n
    rw [ordinaryHypergeometricPolynomial_eval_eq_ordinaryHypergeometric,
      ordinaryHypergeometric_neg_nat_one n _ (hc n)]
    congr 2 <;> push_cast <;> ring
  have hR : 0 < (ascPochhammer ℝ m).eval (m + 5 / 2 : ℝ) / (ascPochhammer ℝ m).eval (3 / 2 : ℝ) :=
    div_pos (ascPochhammer_pos m _ (by positivity)) (ascPochhammer_pos m _ (by norm_num))
  have h32 : (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ≠ 0 := (ascPochhammer_pos m _ (by norm_num)).ne'
  have e : (derivative P).eval 1 = 2 * (m + 2) * (m + 1)
      * ((ascPochhammer ℝ m).eval (m + 5 / 2 : ℝ) / (ascPochhammer ℝ m).eval (3 / 2 : ℝ))
      * ((d * (2 * m + 3) - 2 * (m + 1)) / (2 * m + 3)) := by
    rw [hP]
    simp only [derivative_sub, derivative_C_mul, derivative_ordinaryHypergeometricPolynomial,
      eval_sub, eval_mul, eval_C, hv, ascPochhammer_succ_eval]
    have : (3 / 2 + m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [e]
  have : 0 < d * (2 * m + 3) - 2 * (m + 1) := by linarith
  positivity

/-- The derivative of `χ` is positive on `(0, 1)`. -/
private lemma derivative_magnification_eval_pos {d : ℝ} {m : ℕ} {P : ℝ[X]}
    (hd : 2 * (m + 1) < d * (2 * m + 3))
    (hP : P = C (d + 4 * (m + 2) - 2)
            * ordinaryHypergeometricPolynomial (m + 1) (-(m + 2 : ℕ) : ℝ) (1 / 2)
          - C (2 * (m + 1 : ℝ))
            * ordinaryHypergeometricPolynomial (m + 2) (-(m + 2 : ℕ) : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < (derivative P).eval x := by
  have hd0 : 0 < d := by
    by_contra h
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hD : 0 < d + 4 * (m + 2) - 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set T : ℝ := (m + 2) * (d + 2 * (m + 2)) / (d + 4 * (m + 2) - 2) with hT
  have hdeg : (derivative P).natDegree < m + 2 := by
    have : P.natDegree ≤ m + 2 := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [coeff_magnification hP, ordinaryHypergeometricCoefficient,
        ascPochhammer_eval_neg_natCast_of_lt hk]
      simp
    exact (natDegree_derivative_le P).trans_lt (by omega)
  have hsum : ∀ y : ℝ, (derivative P).eval y
      = ∑ k ∈ Finset.range (m + 2), (derivative P).coeff k * y ^ k :=
    fun y => eval_eq_sum_range' hdeg y
  have hcoeff : ∀ k, (derivative P).coeff k = ordinaryHypergeometricCoefficient
        (-(m + 2 : ℕ) : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) (k + 1) * (k + 1)
      * ((d + 4 * (m + 2) - 2) * (T - (k + 1)) / (m + 2)) := fun k => by
    have hDT : (d + 4 * (m + 2) - 2) * T = (m + 2) * (d + 2 * (m + 2)) := by
      rw [hT, mul_div_cancel₀ _ hD.ne']
    rw [coeff_derivative, coeff_magnification hP, mul_sub (d + 4 * (m + 2) - 2 : ℝ) T, hDT]
    push_cast
    ring
  have hB : ∀ k : ℕ, 0 ≤ ordinaryHypergeometricCoefficient
      (-(m + 2 : ℕ) : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) (k + 1) * (k + 1) :=
    fun k => mul_nonneg (coefficient_self_nonneg _ _) (by positivity)
  have hT0 : 0 ≤ T := div_nonneg (by positivity) hD.le
  have h := Finset.pow_mul_sum_le_sum_mul_pow_of_sign_change (Finset.range (m + 2))
    (e := fun k => (derivative P).coeff k) (m := ⌊T⌋₊) (x := x)
    (fun k _ hk => by
      have : ((k : ℝ) + 1) ≤ T := by
        refine le_trans ?_ (Nat.floor_le hT0)
        exact_mod_cast hk
      rw [hcoeff]
      exact mul_nonneg (hB k) (div_nonneg (mul_nonneg hD.le (by linarith)) (by positivity)))
    (fun k _ hk => by
      have : T ≤ (k : ℝ) + 1 :=
        (Nat.lt_floor_add_one T).le.trans (by exact_mod_cast Nat.succ_le_succ hk)
      rw [hcoeff]
      exact mul_nonpos_of_nonneg_of_nonpos (hB k) (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)) (by positivity))) hx.1.le hx.2.le
  have h1 : ∑ k ∈ Finset.range (m + 2), (derivative P).coeff k = (derivative P).eval 1 := by
    simp [hsum]
  rw [← hsum, h1] at h
  exact (mul_pos (pow_pos hx.1 _) (derivative_magnification_eval_one_pos hd hP)).trans_le h

/-- **The magnification factor of a monomial network is strictly increasing** in `ρ² ∈ [0, 1]`,
for every degree `q ≥ 2` and every input dimension `d ≥ 1` (more generally
`2 (q - 1) < d (2q - 1)`). -/
theorem strictMonoOn_monomialMagnification {d : ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hd : 2 * ((q : ℝ) - 1) < d * (2 * q - 1)) :
    StrictMonoOn (fun x : ℝ => (d + 4 * q - 2) * ₂F₁ (1 - q : ℝ) (-q) (1 / 2 : ℝ) x
      - 2 * (q - 1) * ₂F₁ (-q : ℝ) (-q) (1 / 2 : ℝ) x) (Icc 0 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  obtain ⟨P, hev, hP⟩ := exists_magnification_polynomial d m
  have hf : (fun x : ℝ => (d + 4 * (m + 2 : ℕ) - 2)
          * ₂F₁ (1 - (m + 2 : ℕ) : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) x
        - 2 * ((m + 2 : ℕ) - 1) * ₂F₁ (-(m + 2 : ℕ) : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) x)
      = fun x => P.eval x := by
    funext x
    rw [hev, show (1 - ((m + 2 : ℕ) : ℝ)) = -((m + 1 : ℕ) : ℝ) by push_cast; ring]
    push_cast
    ring
  rw [hf]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (Polynomial.differentiable P).continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  refine derivative_magnification_eval_pos ?_ hP hx
  push_cast at hd
  linear_combination hd

/-- **The magnification factor exceeds the dimension**: `d + 2q ≤ χ(ρ²)`, with equality at
`ρ = 0` (Eq. (J.196)). -/
theorem le_monomialMagnification {d : ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hd : 2 * ((q : ℝ) - 1) < d * (2 * q - 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    d + 2 * q ≤ (d + 4 * q - 2) * ₂F₁ (1 - q : ℝ) (-q) (1 / 2 : ℝ) x
      - 2 * (q - 1) * ₂F₁ (-q : ℝ) (-q) (1 / 2 : ℝ) x := by
  have h := (strictMonoOn_monomialMagnification hq hd).monotoneOn
    (left_mem_Icc.2 zero_le_one) hx hx.1
  simp only [ordinaryHypergeometric_zero, mul_one] at h
  linear_combination h

/-- `(j + 1/2)ₙ` in double factorials. -/
private lemma ascPochhammer_eval_add_half (j n : ℕ) :
    (ascPochhammer ℝ n).eval (j + 1 / 2 : ℝ)
      = ((2 * (j + n) - 1)‼ : ℝ) / (((2 * j - 1)‼ : ℝ) * 2 ^ n) := by
  have hf : ∀ k : ℕ, ((k)‼ : ℝ) ≠ 0 := fun k => by
    exact_mod_cast (Nat.doubleFactorial_pos k).ne'
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    have h : (2 * (j + (n + 1)) - 1)‼ = (2 * (j + n) + 1) * (2 * (j + n) - 1)‼ := by
      rcases Nat.eq_zero_or_pos (j + n) with h0 | h0
      · obtain ⟨rfl, rfl⟩ : j = 0 ∧ n = 0 := by omega
        rfl
      · rw [show 2 * (j + (n + 1)) - 1 = 2 * (j + n) - 1 + 2 by omega,
          Nat.doubleFactorial_add_two]
        congr 1
        omega
    rw [ascPochhammer_succ_eval, ih, h, pow_succ]
    have := hf (2 * j - 1)
    push_cast
    field_simp
    ring

/-- **The magnification factor at `ρ = 1`**, Eq. (J.197). -/
theorem monomialMagnification_one (d : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    (d + 4 * q - 2) * ₂F₁ (1 - q : ℝ) (-q) (1 / 2 : ℝ) (1 : ℝ)
        - 2 * (q - 1) * ₂F₁ (-q : ℝ) (-q) (1 / 2 : ℝ) (1 : ℝ)
      = ((4 * q - 3)‼ : ℝ) / ((2 * q - 1)‼ : ℝ) ^ 2 * (d * (2 * q - 1) + 2 * q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have hc : ∀ n : ℕ, (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 := fun n =>
    (ascPochhammer_pos n _ (by norm_num)).ne'
  have hv : ∀ n : ℕ, ₂F₁ (-n : ℝ) (-(m + 2 : ℕ)) (1 / 2 : ℝ) (1 : ℝ)
      = ((2 * (m + 2 + n) - 1)‼ : ℝ) / (((2 * (m + 2) - 1)‼ : ℝ) * ((2 * n - 1)‼ : ℝ)) := by
    intro n
    have h0 := ascPochhammer_eval_add_half 0 n
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_tsub, Nat.doubleFactorial,
      Nat.cast_one, one_mul] at h0
    rw [ordinaryHypergeometric_neg_nat_one n _ (hc n),
      show (1 / 2 : ℝ) - -((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 / 2 by ring,
      ascPochhammer_eval_add_half, h0]
    field_simp
  have h1 : (1 - ((m + 2 : ℕ) : ℝ)) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, hv, hv]
  have e1 : (2 * (m + 2 + (m + 1)) - 1)‼ = (4 * (m + 2) - 3)‼ := by congr 1; omega
  have e2 : (2 * (m + 2 + (m + 2)) - 1)‼ = (4 * m + 7) * (4 * (m + 2) - 3)‼ := by
    rw [show 2 * (m + 2 + (m + 2)) - 1 = 4 * (m + 2) - 3 + 2 by omega,
      Nat.doubleFactorial_add_two]
    congr 1
  have e3 : (2 * (m + 2) - 1)‼ = (2 * m + 3) * (2 * (m + 1) - 1)‼ := by
    rw [show 2 * (m + 2) - 1 = 2 * (m + 1) - 1 + 2 by omega, Nat.doubleFactorial_add_two]
    congr 1
  rw [e1, e2, e3]
  have : ((2 * (m + 1) - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  push_cast
  field_simp
  ring

end LearningTheory
