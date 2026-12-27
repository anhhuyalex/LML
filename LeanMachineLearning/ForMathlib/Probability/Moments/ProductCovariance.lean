/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Group.Measure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Covariances of products of functions of independent variables

Let `X i` be independent and let `f i`, `h i` be square integrable functions of `X i`. The
covariance of `∏ f i (X i)` and `∏ h i (X i)` is `∏ E f i h i - ∏ E f i ∏ E h i`. This file derives
from this formula two lower bounds, which control from below the variance of a polynomial in
independent variables with nonnegative coefficients.

## Main results

* `ProbabilityTheory.covariance_prod_eval_pi`: the formula for the covariance.
* `ProbabilityTheory.covariance_prod_eval_pi_nonneg`: the covariance is nonnegative when
  `0 ≤ E f i E h i ≤ E f i h i` for all `i`.
* `ProbabilityTheory.variance_mul_prod_integral_sq_le_variance_prod_eval_pi`: the variance of the
  product is at least the variance of one factor times the second moments of the others.
* `ProbabilityTheory.covariance_prod_pow_pi_nonneg`: two monomials in independent variables with
  symmetric laws have a nonnegative covariance.
* `ProbabilityTheory.sum_sq_mul_variance_le_variance_sum`: nonnegative combinations of random
  variables with nonnegative covariances have at least the variance of the independent case.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 9.27 (Gaussian monomials).
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

section Product

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {f h : ∀ i, Ω i → ℝ}

/-- A product of square integrable functions of the coordinates is square integrable. -/
theorem memLp_two_prod_eval_pi (hf : ∀ i, MemLp (f i) 2 (μ i)) :
    MemLp (fun x => ∏ i, f i (x i)) 2 (Measure.pi μ) := by
  have hm : AEStronglyMeasurable (fun x : ∀ i, Ω i => ∏ i, f i (x i)) (Measure.pi μ) :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval μ i)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  simp only [← prod_pow]
  exact Integrable.fintype_prod_dep fun i => (hf i).integrable_sq

/-- **The covariance of two products of functions of independent variables** is
`∏ E f i h i - ∏ E f i ∏ E h i`. -/
theorem covariance_prod_eval_pi (hf : ∀ i, MemLp (f i) 2 (μ i)) (hh : ∀ i, MemLp (h i) 2 (μ i)) :
    cov[fun x => ∏ i, f i (x i), fun x => ∏ i, h i (x i); Measure.pi μ] =
      ∏ i, ∫ x, f i x * h i x ∂μ i - (∏ i, ∫ x, f i x ∂μ i) * ∏ i, ∫ x, h i x ∂μ i := by
  rw [covariance_eq_sub (memLp_two_prod_eval_pi hf) (memLp_two_prod_eval_pi hh),
    integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod,
    ← integral_fintype_prod_eq_prod (fun i x => f i x * h i x)]
  simp only [Pi.mul_apply, prod_mul_distrib]

/-- Two products of functions of independent variables have a nonnegative covariance if
`0 ≤ E f i E h i ≤ E f i h i` for all `i`. -/
theorem covariance_prod_eval_pi_nonneg (hf : ∀ i, MemLp (f i) 2 (μ i))
    (hh : ∀ i, MemLp (h i) 2 (μ i)) (h0 : ∀ i, 0 ≤ (∫ x, f i x ∂μ i) * ∫ x, h i x ∂μ i)
    (h1 : ∀ i, (∫ x, f i x ∂μ i) * ∫ x, h i x ∂μ i ≤ ∫ x, f i x * h i x ∂μ i) :
    0 ≤ cov[fun x => ∏ i, f i (x i), fun x => ∏ i, h i (x i); Measure.pi μ] := by
  rw [covariance_prod_eval_pi hf hh, ← prod_mul_distrib, sub_nonneg]
  exact prod_le_prod₀ (fun i _ => h0 i) fun i _ => h1 i

/-- **The variance of a product of functions of independent variables** is at least the variance of
one of the factors times the second moments of the others. -/
theorem variance_mul_prod_integral_sq_le_variance_prod_eval_pi [DecidableEq ι]
    (hf : ∀ i, MemLp (f i) 2 (μ i)) (i : ι) :
    Var[f i; μ i] * ∏ j ∈ univ.erase i, ∫ x, f j x ^ 2 ∂μ j ≤
      Var[fun x => ∏ i, f i (x i); Measure.pi μ] := by
  have hv (j : ι) : (∫ x, f j x ∂μ j) ^ 2 ≤ ∫ x, f j x ^ 2 ∂μ j := by
    have := variance_nonneg (f j) (μ j)
    rw [variance_eq_sub (hf j)] at this
    simpa using this
  rw [← covariance_self (memLp_two_prod_eval_pi hf).aestronglyMeasurable.aemeasurable,
    covariance_prod_eval_pi hf hf, variance_eq_sub (hf i)]
  simp only [← sq, ← prod_pow, Pi.pow_apply, sub_mul]
  rw [← mul_prod_erase univ (fun j => ∫ x, f j x ^ 2 ∂μ j) (mem_univ i),
    ← mul_prod_erase univ (fun j => (∫ x, f j x ∂μ j) ^ 2) (mem_univ i)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => sq_nonneg _) fun j _ => hv j) (sq_nonneg _)) _

end Product

/-- For a symmetric law on the real line, the product of the moments of orders `a` and `b` is
nonnegative and at most the moment of order `a + b`. -/
theorem integral_pow_mul_integral_pow_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] {a b : ℕ} (hν : Integrable (fun x => ‖x‖ ^ (a + b)) ν) :
    (∫ x, x ^ a ∂ν) * ∫ x, x ^ b ∂ν ∈ Set.Icc 0 (∫ x, x ^ (a + b) ∂ν) := by
  have hodd {n : ℕ} (hn : Odd n) : ∫ x, x ^ n ∂ν = 0 := by
    have := integral_neg_eq_self (fun x : ℝ => x ^ n) ν
    simp only [hn.neg_pow, integral_neg] at this
    linarith
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · refine ⟨mul_nonneg (integral_nonneg fun x => ha.pow_nonneg x)
      (integral_nonneg fun x => hb.pow_nonneg x), ?_⟩
    simpa only [id_eq, Real.norm_eq_abs, ha.pow_abs, hb.pow_abs, (ha.add hb).pow_abs] using
      integral_norm_pow_mul_integral_norm_pow_le (X := id) aestronglyMeasurable_id hν
  · simp [hodd hb, hodd (ha.add_odd hb)]
  · simp [hodd ha, hodd (ha.add_even hb)]
  · simpa [hodd ha] using integral_nonneg fun x => (ha.add_odd hb).pow_nonneg x

/-- **Monomials in independent variables with symmetric laws have nonnegative covariances.** -/
theorem covariance_prod_pow_pi_nonneg {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, (ν i).IsNegInvariant] (hν : ∀ i (n : ℕ), MemLp (fun x => x ^ n) 2 (ν i)) (a b : ι → ℕ) :
    0 ≤ cov[fun x => ∏ i, x i ^ a i, fun x => ∏ i, x i ^ b i; Measure.pi ν] := by
  have key (i : ι) := integral_pow_mul_integral_pow_mem_Icc (a := a i) (b := b i) (ν := ν i)
    (by simpa only [norm_pow] using ((hν i _).integrable one_le_two).norm)
  exact covariance_prod_eval_pi_nonneg (fun i => hν i _) (fun i => hν i _) (fun i => (key i).1)
    fun i => by
      have := (key i).2
      simp only [pow_add] at this
      exact this

/-- Let `Y i` have nonnegative covariances. A combination with nonnegative coefficients `c i` has a
variance at least `∑ c i ^ 2 Var (Y i)`, its value for uncorrelated variables. -/
theorem sum_sq_mul_variance_le_variance_sum {Ω κ : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {s : Finset κ} {Y : κ → Ω → ℝ} {c : κ → ℝ} (hY : ∀ i ∈ s, MemLp (Y i) 2 P)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hcov : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ cov[Y i, Y j; P]) :
    ∑ i ∈ s, c i ^ 2 * Var[Y i; P] ≤ Var[fun ω => ∑ i ∈ s, c i * Y i ω; P] := by
  rw [variance_fun_sum' fun i hi => (hY i hi).const_mul (c i)]
  refine sum_le_sum fun i hi => ?_
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j =>
    cov[fun ω => c i * Y i ω, fun ω => c j * Y j ω; P]) (fun j hj => ?_) hi)
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hY i hi).aestronglyMeasurable.aemeasurable]
    ring
  · rw [covariance_const_mul_left, covariance_const_mul_right]
    exact mul_nonneg (hc i hi) (mul_nonneg (hc j hj) (hcov i hi j hj))

end ProbabilityTheory
