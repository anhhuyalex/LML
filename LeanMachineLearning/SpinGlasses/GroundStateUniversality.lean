/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.ExpectedMaxUniversality
import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Universality of the ground state energy of the Sherrington–Kirkpatrick model

The expected ground state energy `𝔼 min_σ n ^ (-3/2) ∑_{i < j} X i j σ i σ j` depends on the law of
the independent couplings `X i j` only up to an error of order `n ^ (-1/6)`, as long as they have
mean zero, variance one and a bounded third absolute moment.

## Main results

* `SpinGlasses.abs_integral_min_sk_sub_gaussian_le`

## References

* [R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 9.3].
* [S. Chatterjee, *A simple invariance theorem*, arXiv:math/0508213, 2005].
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The minimum of a function is the opposite of the maximum of its opposite. -/
private lemma min_eq_neg_max_neg {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) :
    f.min = -Function.max fun σ => -f σ := by
  refine le_antisymm (le_neg.2 (Finset.sup'_le _ _ fun σ hσ => ?_))
    (Finset.le_inf' _ _ fun σ hσ => ?_)
  · exact neg_le_neg (Finset.inf'_le _ hσ)
  · exact neg_le.2 (Finset.le_sup' (fun σ => -f σ) hσ)

/-- The number of pairs `i < j` is at most `n²`. -/
private lemma card_pairs_le (n : ℕ) :
    (Fintype.card {p : Fin n × Fin n // p.1 < p.2} : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h := Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 < p.2
  rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h
  exact_mod_cast h

/-- The cube root of a real number, as defined in Mathlib, is nonnegative also for a negative
number. -/
private lemma rpow_one_third_nonneg (x : ℝ) : 0 ≤ x ^ (1 / 3 : ℝ) := by
  obtain h | h := le_or_gt 0 x
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h, one_div_mul_eq_div, Real.cos_pi_div_three]
    positivity

/-- The size of the error for the couplings `n ^ (-3/2)` and `n ≥ 1` spins. -/
private lemma log_rpow_mul_rpow_le {n : ℕ} (hn : (0 : ℝ) < n) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    {m : {p : Fin n × Fin n // p.1 < p.2} → ℝ} (hm0 : ∀ k, 0 ≤ m k) (hm : ∀ k, m k ≤ ρ) :
    Real.log (Fintype.card (Fin n → ℤˣ)) ^ (2 / 3 : ℝ) *
      (∑ k, ((n : ℝ) ^ (-3 / 2 : ℝ)) ^ 3 * m k) ^ (1 / 3 : ℝ) ≤
        ρ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) := by
  have hlog : Real.log (Fintype.card (Fin n → ℤˣ)) ≤ n := by
    have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    simpa using mul_le_of_le_one_right hn.le h2
  have hpow : ((n : ℝ) ^ (-3 / 2 : ℝ)) ^ 3 * (n : ℝ) ^ 2 = (n : ℝ) ^ (-5 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_natCast, ← Real.rpow_add hn]
    norm_num
  have hsum : ∑ k, ((n : ℝ) ^ (-3 / 2 : ℝ)) ^ 3 * m k ≤ (n : ℝ) ^ (-5 / 2 : ℝ) * ρ := by
    rw [← Finset.mul_sum, ← hpow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hm k).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (card_pairs_le n) hρ0
  calc _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (-5 / 2 : ℝ) * ρ) ^ (1 / 3 : ℝ) := by
        have h0 : 0 ≤ ∑ k, ((n : ℝ) ^ (-3 / 2 : ℝ)) ^ 3 * m k :=
          Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hm0 k)
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) hρ0, ← Real.rpow_mul hn.le, ← mul_assoc]
        rw [← Real.rpow_add hn, mul_comm]
        norm_num

/-- **Universality of the ground state energy of the Sherrington–Kirkpatrick model.** Let the
couplings `X k`, for the pairs `k = (i, j)` with `i < j`, be independent with mean zero, variance
one and third absolute moment at most `ρ`. Then the expected minimum over the configurations of
`n ^ (-3/2) ∑_{i < j} X i j σ i σ j` differs from its value for standard Gaussian couplings by at
most `2 ρ ^ (1/3) n ^ (-1/6)`. -/
theorem abs_integral_min_sk_sub_gaussian_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : {p : Fin n × Fin n // p.1 < p.2} → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P)
    (h1 : ∀ k, ∫ ω, X k ω ∂P = 0) (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1) {ρ : ℝ}
    (hρ : ∀ k, ∫ ω, |X k ω| ^ 3 ∂P ≤ ρ) :
    |∫ ω, (fun σ : Fin n → ℤˣ =>
          (n : ℝ) ^ (-3 / 2 : ℝ) * ∑ k, X k ω * (σ k.val.1 * σ k.val.2 : ℤ)).min ∂P -
        ∫ g, (fun σ : Fin n → ℤˣ =>
          (n : ℝ) ^ (-3 / 2 : ℝ) * ∑ k : {p : Fin n × Fin n // p.1 < p.2},
            g k * (σ k.val.1 * σ k.val.2 : ℤ)).min
            ∂(Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => gaussianReal 0 1)| ≤
      2 * (ρ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ)) := by
  let a : {p : Fin n × Fin n // p.1 < p.2} → (Fin n → ℤˣ) → ℝ := fun k σ =>
    -((n : ℝ) ^ (-3 / 2 : ℝ) * (σ k.val.1 * σ k.val.2 : ℤ))
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have ha : ∀ k σ, |a k σ| ≤ (n : ℝ) ^ (-3 / 2 : ℝ) := fun k σ => by
    have hu : |((σ k.val.1 * σ k.val.2 : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, abs_mul, Int.isUnit_iff_abs_eq.1 (σ _).isUnit,
        Int.isUnit_iff_abs_eq.1 (σ _).isUnit]
      simp
    rw [abs_neg, abs_mul, hu, mul_one]
    exact (abs_of_nonneg (Real.rpow_nonneg hn0 _)).le
  have hmin : ∀ x : {p : Fin n × Fin n // p.1 < p.2} → ℝ, (fun σ : Fin n → ℤˣ =>
      (n : ℝ) ^ (-3 / 2 : ℝ) * ∑ k, x k * (σ k.val.1 * σ k.val.2 : ℤ)).min =
        -Function.max fun σ => ∑ k, x k * a k σ := fun x => by
    rw [min_eq_neg_max_neg]
    congr 2
    ext σ
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [a]; ring
  simp only [hmin, integral_neg]
  rw [neg_sub_neg, abs_sub_comm]
  refine (abs_integral_max_sum_mul_sub_gaussian_le_rpow ha hX hXm hX3 h1 h2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rcases isEmpty_or_nonempty {p : Fin n × Fin n // p.1 < p.2} with he | ⟨⟨k⟩⟩
  · simpa using mul_nonneg (rpow_one_third_nonneg ρ) (Real.rpow_nonneg hn0 _)
  · have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos k.val.1)
    have hρ0 : 0 ≤ ρ := (integral_nonneg fun ω => by positivity).trans (hρ k)
    exact log_rpow_mul_rpow_le hn hρ0 (fun k => integral_nonneg fun ω => by positivity) hρ

end SpinGlasses
