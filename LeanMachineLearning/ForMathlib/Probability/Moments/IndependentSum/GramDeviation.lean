/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Gram matrix of finitely many vectors with independent entries

Let the vectors `x a ∈ ℝ^I`, for `a` in a finite set `ι`, have independent entries with mean `0`,
variance `1` and fourth moments at most `m`. The entries `∑ i, x a i * x b i` of their Gram matrix
have the mean `|I|` for `a = b` and `0` otherwise, and the variance at most `m |I|`. So if `ι` is
fixed and `I` is large, then the vectors are nearly orthogonal, and the squared norm of
`∑ a, y a • x a` is close to `|I|` or smaller for all coefficients `y` of norm at most `1`.

## Main results

* `ProbabilityTheory.integral_sum_sq_gram_sub_le`: the mean squared deviation of the Gram matrix.
* `ProbabilityTheory.integral_sum_sq_gram_sub_le_of_abs_le`: the case of bounded entries.
* `ProbabilityTheory.sum_sq_sum_mul_le`: the bound for all linear combinations in terms of this
  deviation.

## References

* R. Vershynin, *High-Dimensional Probability*, Section 3.1 and Theorem 4.6.1: concentration of the
  norm and of the Gram matrix for sub-Gaussian entries. For a fixed number of vectors the second
  moments of the deviation are enough, and they need fourth moments of the entries only.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] {μ : ι → I → Measure ℝ}
  [∀ a i, IsProbabilityMeasure (μ a i)] {m : ℝ}

/-- One term of the Gram matrix has the variance at most `m`. -/
private theorem integral_sq_mul_sub_le {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (h1 : ∀ a, ∫ y, y ∂ν a = 0) (h2 : ∀ a, ∫ y, y ^ 2 ∂ν a = 1)
    (h4 : ∀ a, MemLp (fun y => y) 4 (ν a)) (hm : ∀ a, ∫ y, y ^ 4 ∂ν a ≤ m) (a b : ι) :
    ∫ x : ι → ℝ, (x a * x b - if a = b then 1 else 0) ^ 2 ∂(Measure.pi ν) ≤ m := by
  have hm1 : 1 ≤ m := by
    have h := sq_integral_le_integral_sq (P := ν a) (f := fun y => y ^ 2) (by
      simpa [← pow_mul, (show Even 4 by decide).pow_abs] using
        (h4 a).integrable_norm_pow (by decide : 4 ≠ 0))
    rw [h2, one_pow] at h
    simpa only [← pow_mul] using h.trans (by simpa only [← pow_mul] using hm a)
  simp only [sq]
  rw [(integral_centered_mul_centered_pi h1 h2 h4 a b a b).2]
  rcases eq_or_ne a b with rfl | hab
  · simpa using (by linarith [hm a] : 1 + 1 + ((∫ y, y ^ 4 ∂ν a) - 3) ≤ m)
  · simpa [hab, hab.symm] using hm1

/-- One entry of the Gram matrix: the deviation from the mean is square integrable, with the second
moment at most `|I| m`. -/
private theorem memLp_and_integral_sq_gram_entry_sub_le (h1 : ∀ a i, ∫ y, y ∂μ a i = 0)
    (h2 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1) (h4 : ∀ a i, MemLp (fun y => y) 4 (μ a i))
    (hm : ∀ a i, ∫ y, y ^ 4 ∂μ a i ≤ m) (a b : ι) :
    MemLp (fun z : I → ι → ℝ => ∑ i, (z i a * z i b - if a = b then 1 else 0)) 2
        (Measure.pi fun i => Measure.pi fun a => μ a i) ∧
      ∫ z : I → ι → ℝ, (∑ i, (z i a * z i b - if a = b then 1 else 0)) ^ 2
        ∂(Measure.pi fun i => Measure.pi fun a => μ a i) ≤ Fintype.card I * m := by
  have hL (i : I) : MemLp (fun x : ι → ℝ => x a * x b - if a = b then 1 else 0) 2
      (Measure.pi fun a => μ a i) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simp only [sq]
    exact (integral_centered_mul_centered_pi (fun a => h1 a i) (fun a => h2 a i) (fun a => h4 a i)
      a b a b).1
  have hmean (i : I) : ∫ x : ι → ℝ, (x a * x b - if a = b then 1 else 0)
      ∂(Measure.pi fun a => μ a i) = 0 := by
    have h42 (c : ι) := memLp_eval_pi (ν := fun a => μ a i) c ((h4 c i).mono_exponent
      (by norm_num : (2 : ENNReal) ≤ 4))
    have hi : Integrable (fun x : ι → ℝ => x a * x b) (Measure.pi fun a => μ a i) :=
      (h42 a).integrable_mul (h42 b)
    rw [integral_sub hi (integrable_const _), integral_mul_eval_pi (fun a => h1 a i)
      (fun a => h2 a i)]
    simp
  obtain ⟨hS, he⟩ := memLp_and_integral_sq_sum_pi (μ := fun i => Measure.pi fun a => μ a i)
    (X := fun _ x => x a * x b - if a = b then 1 else 0) hL hmean
  refine ⟨hS, he.trans_le ((Finset.sum_le_card_nsmul _ _ m fun i _ => ?_).trans_eq (by simp))⟩
  exact integral_sq_mul_sub_le (fun a => h1 a i) (fun a => h2 a i) (fun a => h4 a i)
    (fun a => hm a i) a b

/-- **The mean squared deviation of a Gram matrix.** Let the entries of the vectors `x a ∈ ℝ^I` be
independent with mean `0`, variance `1` and fourth moments at most `m`. Then the sum over `a`, `b`
of the squared differences between `∑ i, x a i * x b i` and its mean is integrable, with a mean of
at most `|ι|² |I| m`. -/
theorem integral_sum_sq_gram_sub_le (h1 : ∀ a i, ∫ y, y ∂μ a i = 0)
    (h2 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1) (h4 : ∀ a i, MemLp (fun y => y) 4 (μ a i))
    (hm : ∀ a i, ∫ y, y ^ 4 ∂μ a i ≤ m) :
    Integrable (fun x : ι → I → ℝ => ∑ a, ∑ b, (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2)
        (Measure.pi fun a => Measure.pi (μ a)) ∧
      ∫ x : ι → I → ℝ, ∑ a, ∑ b, (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2
        ∂(Measure.pi fun a => Measure.pi (μ a)) ≤
          (Fintype.card ι : ℝ) ^ 2 * (Fintype.card I * m) := by
  have hmp := measurePreserving_pi_pi_swap μ
  have hL := memLp_and_integral_sq_gram_entry_sub_le h1 h2 h4 hm
  have hi (a b : ι) : Integrable (fun x : ι → I → ℝ =>
      (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2)
        (Measure.pi fun a => Measure.pi (μ a)) :=
    hmp.integrable_comp_of_integrable (hL a b).1.integrable_sq
  have hsq (a b : ι) : ∫ x : ι → I → ℝ, (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2
      ∂(Measure.pi fun a => Measure.pi (μ a)) ≤ Fintype.card I * m :=
    (hmp.integral_comp_of_aestronglyMeasurable
      (g := fun z : I → ι → ℝ => (∑ i, (z i a * z i b - if a = b then 1 else 0)) ^ 2)
        (by fun_prop)).trans_le (hL a b).2
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp only [integral_finsetSum _ fun b _ => hi _ b]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hsq a b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The mean squared deviation of a Gram matrix for bounded entries:** if the entries have mean
`0` and variance `1` and are almost surely in `[-R, R]`, then the fourth moments are at most `R²`,
and the bound of `integral_sum_sq_gram_sub_le` is `|ι|² |I| R²`. -/
theorem integral_sum_sq_gram_sub_le_of_abs_le (h1 : ∀ a i, ∫ y, y ∂μ a i = 0)
    (h2 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1) {R : ℝ} (hR : ∀ a i, ∀ᵐ y ∂μ a i, |y| ≤ R) :
    Integrable (fun x : ι → I → ℝ => ∑ a, ∑ b, (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2)
        (Measure.pi fun a => Measure.pi (μ a)) ∧
      ∫ x : ι → I → ℝ, ∑ a, ∑ b, (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2
        ∂(Measure.pi fun a => Measure.pi (μ a)) ≤
          (Fintype.card ι : ℝ) ^ 2 * (Fintype.card I * R ^ 2) := by
  have h4 (y : ℝ) (hy : |y| ≤ R) : y ^ 4 ≤ R ^ 2 * y ^ 2 := by
    have := mul_le_mul_of_nonneg_right (sq_le_sq.2 (hy.trans (le_abs_self R))) (sq_nonneg y)
    linarith [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
  refine integral_sum_sq_gram_sub_le h1 h2 (fun a i => .of_bound (by fun_prop) R (hR a i))
    fun a i => ?_
  have hi : Integrable (fun y => y ^ 2) (μ a i) := integrable_of_integral_eq_one (h2 a i)
  refine (integral_mono_of_nonneg (.of_forall fun y => by positivity) (hi.const_mul (R ^ 2))
    ((hR a i).mono h4)).trans_eq ?_
  rw [integral_const_mul, h2, mul_one]

/-- **The squared norm of a linear combination and the Gram matrix.** For vectors `x a ∈ ℝ^I` and
coefficients `y` of norm at most `1`, the squared norm of `∑ a, y a • x a` is at most `|I|` plus the
Frobenius norm of the difference between the Gram matrix and `|I|` times the identity matrix. -/
theorem sum_sq_sum_mul_le (x : ι → I → ℝ) {y : ι → ℝ} (hy : ∑ a, y a ^ 2 ≤ 1) :
    ∑ i, (∑ a, y a * x a i) ^ 2 ≤ Fintype.card I +
      √(∑ a, ∑ b, (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2) := by
  have e : ∑ i, (∑ a, y a * x a i) ^ 2 = Fintype.card I * ∑ a, y a ^ 2 +
      ∑ p : ι × ι, (y p.1 * y p.2) * ∑ i, (x p.1 i * x p.2 i - if p.1 = p.2 then 1 else 0) := by
    simp only [Finset.sum_sub_distrib, mul_sub, Fintype.sum_prod_type, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have h1 : ∑ i, (∑ a, y a * x a i) ^ 2 = ∑ a, ∑ b, y a * y b * ∑ i, x a i * x b i := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ a, y a * y a * (Fintype.card I : ℝ) = Fintype.card I * ∑ a, y a ^ 2 := by
      rw [← Finset.sum_mul, mul_comm]
      simp only [sq]
    rw [h1, h2]
    ring
  have h2 : ∑ p : ι × ι, (y p.1 * y p.2) ^ 2 ≤ 1 := by
    simp only [mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (mul_le_of_le_one_right (Finset.sum_nonneg fun a _ => sq_nonneg _) hy).trans hy
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : ι × ι => y p.1 * y p.2)
    fun p => ∑ i, (x p.1 i * x p.2 i - if p.1 = p.2 then 1 else 0)
  rw [Fintype.sum_prod_type fun p : ι × ι =>
    (∑ i, (x p.1 i * x p.2 i - if p.1 = p.2 then 1 else 0)) ^ 2] at h3
  have h4 := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 h2) (Real.sqrt_nonneg
    (∑ a, ∑ b, (∑ i, (x a i * x b i - if a = b then 1 else 0)) ^ 2))
  have h5 := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith

end ProbabilityTheory
