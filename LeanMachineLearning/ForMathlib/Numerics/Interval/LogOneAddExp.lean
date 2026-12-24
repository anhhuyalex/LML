/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Numerics.Interval.LogGaussianCdf
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.LogCoshHalfLine
import TauCeti.Probability.Cdf

/-!
# Computable enclosures of the Gaussian averages of `log (1 + exp (-a z))` and `log (2 cosh (a z))`

For a rational `a = p / q ≥ 0` this file encloses `log (1 + exp (-a z))` and its first two
derivatives on dyadic cells, and then the integral of this function over `(0, ∞)` for the standard
Gaussian law. On the right tail the function lies between `0` and `exp (-a z)`. The average of
`log (2 cosh (a z))` follows, because it is `2 a / √(2 π)` plus twice such an integral.

## Main results

* `logOneAddExpCell`: the enclosures on a cell.
* `logTwoMulCoshAverage`, `integral_log_two_mul_cosh_mem`: the average of `log (2 cosh (a z))`.
* `integral_log_two_mul_cosh_mem_Icc`: explicit bounds from two comparisons of dyadic numbers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

private theorem Real.hasDerivAt_exp_neg_mul (a z : ℝ) :
    HasDerivAt (fun z => exp (-(a * z))) (-(a * exp (-(a * z)))) z :=
  (((hasDerivAt_id' z).const_mul a).fun_neg.exp).congr_deriv (by ring)

/-- The derivative of `z ↦ log (1 + exp (-a z))`. -/
theorem Real.hasDerivAt_log_one_add_exp_neg_mul (a z : ℝ) :
    HasDerivAt (fun z => log (1 + exp (-(a * z))))
      (-(a * (exp (-(a * z)) / (1 + exp (-(a * z)))))) z :=
  (((hasDerivAt_exp_neg_mul a z).const_add 1).log (by positivity)).congr_deriv (by ring)

/-- The derivative of `z ↦ -a exp (-a z) / (1 + exp (-a z))` is `a² F (1 - F)` for
`F = exp (-a z) / (1 + exp (-a z))`. -/
theorem Real.hasDerivAt_exp_neg_mul_div_one_add (a z : ℝ) :
    HasDerivAt (fun z => -(a * (exp (-(a * z)) / (1 + exp (-(a * z))))))
      (a * a * (exp (-(a * z)) / (1 + exp (-(a * z))) *
        (1 - exp (-(a * z)) / (1 + exp (-(a * z)))))) z := by
  have h1 := hasDerivAt_exp_neg_mul a z
  have hp : (1 + exp (-(a * z)) : ℝ) ≠ 0 := by positivity
  refine (((h1.fun_div (h1.const_add 1) hp).const_mul a).fun_neg).congr_deriv ?_
  field_simp
  ring

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- An enclosure of `exp (-a)` for `a = n / d`. -/
def expNegRat (n : ℤ) (d prec : ℕ) : Interval Dyadic := exp (rat (mkRat (-n) d) prec) prec

theorem expNegRat_def (n : ℤ) (d prec : ℕ) :
    expNegRat n d prec = exp (rat (mkRat (-n) d) prec) prec := rfl

theorem expNegRat_mem (n : ℤ) (d prec : ℕ) : rexp (-(n / d)) ∈ expNegRat n d prec := by
  have h := exp_mem (mkRat_mem (-n) d prec) prec
  rwa [Int.cast_neg, neg_div] at h

/-- Enclosures of `log (1 + exp (-a z))` and its derivative at the centre of the cell
`[j / 2ᵉ, (j + 1) / 2ᵉ]`, and of its second derivative on the cell, for `a = p / q ≥ 0`. The second
derivative `a² F (1 - F)` is computed as `a² (1 / 4 - (F - 1 / 2)²)`, where `F` occurs only once, so
that the enclosure is not widened by the dependency of the factors. -/
def logOneAddExpCell (p : ℤ) (q e prec : ℕ) (j : ℤ) :
    Interval Dyadic × Interval Dyadic × Interval Dyadic :=
  let one := Interval.singleton (Dyadic.ofIntWithPrec 1 0)
  let A := rat (mkRat p q) prec
  let E := expNegRat (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
  let E' := Interval.Icc (expNegRat (p * (j + 1)) (q * 2 ^ e) prec).lb
    (expNegRat (p * j) (q * 2 ^ e) prec).ub
  let F := div E' (one.add E') prec
  (log (one.add E) prec, (A.mul (div E (one.add E) prec)).neg,
    (A.mul A).mul ((Interval.singleton (Dyadic.ofIntWithPrec 1 2)).sub
      ((F.sub (Interval.singleton (Dyadic.ofIntWithPrec 1 1))).pow 2)))

theorem logOneAddExpCell_def (p : ℤ) (q e prec : ℕ) (j : ℤ) :
    logOneAddExpCell p q e prec j =
      letI one := Interval.singleton (Dyadic.ofIntWithPrec 1 0)
      letI A := rat (mkRat p q) prec
      letI E := expNegRat (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
      letI E' := Interval.Icc (expNegRat (p * (j + 1)) (q * 2 ^ e) prec).lb
        (expNegRat (p * j) (q * 2 ^ e) prec).ub
      letI F := div E' (one.add E') prec
      (log (one.add E) prec, (A.mul (div E (one.add E) prec)).neg,
        (A.mul A).mul ((Interval.singleton (Dyadic.ofIntWithPrec 1 2)).sub
        ((F.sub (Interval.singleton (Dyadic.ofIntWithPrec 1 1))).pow 2))) := rfl

private theorem one_mem : (1 : ℝ) ∈ Interval.singleton (Dyadic.ofIntWithPrec 1 0) := by
  simpa using ofIntWithPrec_mem 1 0

theorem logOneAddExpCell_mem {p : ℤ} (hp : 0 ≤ p) (q e prec : ℕ) (j : ℤ) :
    Real.log (1 + rexp (-(p / q * ((2 * j + 1) / 2 ^ (e + 1))))) ∈
      (logOneAddExpCell p q e prec j).1 ∧
    -(p / q * (rexp (-(p / q * ((2 * j + 1) / 2 ^ (e + 1)))) /
      (1 + rexp (-(p / q * ((2 * j + 1) / 2 ^ (e + 1))))))) ∈
      (logOneAddExpCell p q e prec j).2.1 ∧
    ∀ z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e),
      p / q * (p / q) * (rexp (-(p / q * z)) / (1 + rexp (-(p / q * z))) *
        (1 - rexp (-(p / q * z)) / (1 + rexp (-(p / q * z))))) ∈
        (logOneAddExpCell p q e prec j).2.2 := by
  have ha : (0 : ℝ) ≤ p / q := div_nonneg (by exact_mod_cast hp) (Nat.cast_nonneg q)
  have hA := mkRat_mem p q prec
  have hE := expNegRat_mem (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
  have hE1 := expNegRat_mem (p * (j + 1)) (q * 2 ^ e) prec
  have hE2 := expNegRat_mem (p * j) (q * 2 ^ e) prec
  push_cast at hE hE1 hE2
  rw [mul_div_mul_comm] at hE hE1 hE2
  rw [logOneAddExpCell_def]
  refine ⟨log_mem prec (add_mem one_mem hE),
    neg_mem (mul_mem hA (div_mem hE (add_mem one_mem hE) prec)), fun z hz => ?_⟩
  have hz' : rexp (-(p / q * z)) ∈ Interval.Icc (expNegRat (p * (j + 1)) (q * 2 ^ e) prec).lb
      (expNegRat (p * j) (q * 2 ^ e) prec).ub := mem_iff_mem_map.2 (Interval.mem_Icc_of_le hE1
    (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hz.2 ha)))
    (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hz.1 ha))) hE2)
  have hF := div_mem hz' (add_mem one_mem hz') prec
  convert mul_mem (mul_mem hA hA) (sub_mem (ofIntWithPrec_mem 1 2)
    (pow_mem 2 (sub_mem hF (ofIntWithPrec_mem 1 1)))) using 2
  push_cast
  ring

/-- An enclosure of the integral of `log (1 + exp (-a z))` over `(0, ∞)` for the standard Gaussian
law, for `a = p / q ≥ 0`, by `n` cells of length `2⁻ᵉ` and a bound for the tail. -/
def logOneAddExpIntegral (C : Interval Dyadic) (p : ℤ) (q e prec n : ℕ) : Interval Dyadic :=
  let Q := gaussianQuadrature (logOneAddExpCell p q e prec) C e prec 0 n
  Q.2.add (.Icc (Interval.singleton (Dyadic.ofIntWithPrec 0 0)).lb
    ((expNegRat (p * n) (q * 2 ^ e) prec).mul
      ((Interval.singleton (Dyadic.ofIntWithPrec 1 0)).sub Q.1.2)).ub)

theorem logOneAddExpIntegral_def (C : Interval Dyadic) (p : ℤ) (q e prec n : ℕ) :
    logOneAddExpIntegral C p q e prec n =
      letI Q := gaussianQuadrature (logOneAddExpCell p q e prec) C e prec 0 n
      Q.2.add (.Icc (Interval.singleton (Dyadic.ofIntWithPrec 0 0)).lb
        ((expNegRat (p * n) (q * 2 ^ e) prec).mul
          ((Interval.singleton (Dyadic.ofIntWithPrec 1 0)).sub Q.1.2)).ub) := rfl

theorem setIntegral_Ioi_log_one_add_exp_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) {p : ℤ}
    (hp : 0 ≤ p) (q e prec n : ℕ) :
    ∫ z in Ioi 0, Real.log (1 + rexp (-(p / q * z))) ∂gaussianReal 0 1 ∈
      logOneAddExpIntegral C p q e prec n := by
  have ha : (0 : ℝ) ≤ p / q := div_nonneg (by exact_mod_cast hp) (Nat.cast_nonneg q)
  set γ := gaussianReal 0 1
  set u : ℝ := n / 2 ^ e with hu
  have hu0 : 0 ≤ u := by positivity
  have hi : Integrable (fun z => Real.log (1 + rexp (-(p / q * z)))) γ :=
    integrable_log_one_add_exp_neg_mul_gaussianReal _
  have hQ := setIntegral_mem_gaussianQuadrature hC e prec 0 n hi
    (fun z _ => hasDerivAt_log_one_add_exp_neg_mul _ z)
    (fun z _ => hasDerivAt_exp_neg_mul_div_one_add _ z)
    (fun j _ _ => (logOneAddExpCell_mem hp q e prec j).1)
    (fun j _ _ => (logOneAddExpCell_mem hp q e prec j).2.1)
    fun j _ _ => (logOneAddExpCell_mem hp q e prec j).2.2
  have hF := cdf_mem_gaussianNode hC (0 + n) (2 ^ e) prec
  rw [← gaussianQuadrature_fst (logOneAddExpCell p q e prec)] at hF
  have hE := expNegRat_mem (p * n) (q * 2 ^ e) prec
  push_cast at hQ hF hE
  rw [mul_div_mul_comm, ← hu] at hE
  rw [zero_add, zero_div, ← hu] at hQ
  rw [zero_add, ← hu] at hF
  have h0 (z : ℝ) : 0 ≤ Real.log (1 + rexp (-(p / q * z))) :=
    log_nonneg (by linarith [exp_pos (-(p / q * z : ℝ))])
  have hle : ∫ z in Ioi u, Real.log (1 + rexp (-(p / q * z))) ∂γ ≤
      rexp (-(p / q * u)) * (1 - cdf γ u) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn measurableSet_Ioi
      fun z hz => ?_
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left]
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Set.mem_Ioi.1 hz).le ha))
  rw [← Ioc_union_Ioi_eq_Ioi hu0, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hi.integrableOn hi.integrableOn, logOneAddExpIntegral_def]
  have hz : (0 : ℝ) ∈ Interval.singleton (Dyadic.ofIntWithPrec 0 0) := by
    simpa using ofIntWithPrec_mem 0 0
  exact add_mem hQ (mem_iff_mem_map.2 (Interval.mem_Icc_of_le hz (integral_nonneg h0) hle
    (mul_mem hE (sub_mem one_mem hF))))

/-- An enclosure of the average of `log (2 cosh (a z))` over a standard Gaussian `z`, for
`a = p / q ≥ 0`, by `n` cells of length `2⁻ᵉ` on the positive half-line. -/
def logTwoMulCoshAverage (C : Interval Dyadic) (p : ℤ) (q e prec n : ℕ) : Interval Dyadic :=
  let two := Interval.singleton (Dyadic.ofIntWithPrec 2 0)
  ((two.mul (rat (mkRat p q) prec)).mul C).add
    (two.mul (logOneAddExpIntegral C (2 * p) q e prec n))

theorem logTwoMulCoshAverage_def (C : Interval Dyadic) (p : ℤ) (q e prec n : ℕ) :
    logTwoMulCoshAverage C p q e prec n =
      letI two := Interval.singleton (Dyadic.ofIntWithPrec 2 0)
      ((two.mul (rat (mkRat p q) prec)).mul C).add
        (two.mul (logOneAddExpIntegral C (2 * p) q e prec n)) := rfl

/-- **Certified quadrature for the average of `log (2 cosh (a z))`** over a standard Gaussian
`z`. -/
theorem integral_log_two_mul_cosh_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) {p : ℤ}
    (hp : 0 ≤ p) (q e prec n : ℕ) :
    ∫ z, Real.log (2 * Real.cosh (p / q * z)) ∂gaussianReal 0 1 ∈
      logTwoMulCoshAverage C p q e prec n := by
  have h2 : (2 : ℝ) ∈ Interval.singleton (Dyadic.ofIntWithPrec 2 0) := by
    simpa using ofIntWithPrec_mem 2 0
  have h := setIntegral_Ioi_log_one_add_exp_mem hC (mul_nonneg zero_le_two hp) q e prec n
  push_cast at h
  rw [integral_log_two_mul_cosh_mul_gaussianReal, ← mul_div_assoc]
  rw [logTwoMulCoshAverage_def, mul_div_assoc]
  refine add_mem (mul_mem (mul_mem h2 (mkRat_mem p q prec)) hC) (mul_mem h2 ?_)
  simpa only [mul_div_assoc] using h

/-- **A certificate for the average of `log (2 cosh (a z))`:** two comparisons of dyadic numbers,
which can be proved by `decide +kernel`, give explicit lower and upper bounds. -/
theorem integral_log_two_mul_cosh_mem_Icc {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) {p : ℤ}
    (hp : 0 ≤ p) (q e prec n : ℕ) {k : ℕ} {l u : ℤ}
    (h : ((Dyadic.ofIntWithPrec l k : Dyadic) : WithBot Dyadic) ≤
        (logTwoMulCoshAverage C p q e prec n).lb ∧
      (logTwoMulCoshAverage C p q e prec n).ub ≤
        ((Dyadic.ofIntWithPrec u k : Dyadic) : WithTop Dyadic)) :
    ∫ z, Real.log (2 * Real.cosh (p / q * z)) ∂gaussianReal 0 1 ∈
      Icc (l / 2 ^ k : ℝ) (u / 2 ^ k) := by
  have hm := integral_log_two_mul_cosh_mem hC hp q e prec n
  have h1 := toReal_le_of_mem hm h.1
  have h2 := le_toReal_of_mem hm h.2
  rw [toReal_ofIntWithPrec] at h1 h2
  exact ⟨h1, h2⟩

end Inclusion.IntervalDyadicReal
