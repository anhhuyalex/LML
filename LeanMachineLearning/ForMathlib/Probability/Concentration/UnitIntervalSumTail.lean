/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.BinaryLowerBounds
import TauCeti.Probability.Concentration.BinaryRelativeEntropy

/-!
# Tail bounds of Okamoto for sums of variables with values in `[0, 1]`

Let `S` be the sum of `n` independent variables with values in `[0, 1]`. Hoeffding's bound for the
tails of `S` in terms of the relative entropy (Tau Ceti), and the lower bounds for the binary
relative entropy of `BinaryLowerBounds.lean`, give Gaussian tails

* with the variance `p (1 - p)`, for the upper tail if `p ≥ 1 / 2` and for the lower tail if
  `p ≤ 1 / 2`;
* for `√S`, with a variance that depends neither on `n` nor on `p`.

Okamoto proved these bounds for the binomial law.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_sq_div`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_sq_div`: the bounds with `p (1 - p)`.
* `ProbabilityTheory.iIndepFun.measureReal_sqrt_sum_ge_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sqrt_sum_le_le`: the bounds for the square root.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 2.12 and 2.13.
* M. Okamoto, *Some inequalities relating to the partial sum of binomial probabilities*, Annals of
  the Institute of Statistical Mathematics 10 (1958), 29-35.
-/

public section

open MeasureTheory Real Set TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
  {p ε : ℝ}

/-- A sum of variables with values in `[0, 1]` is at most the number of its terms. -/
private theorem measureReal_lt_sum_eq_zero (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | (s.card : ℝ) < ∑ i ∈ s, X i ω} = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  refine .inl (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 ((s.eventually_all).2 h01)))
  simp only [mem_ofPred_eq] at hω ⊢
  intro h
  have := Finset.sum_le_card_nsmul s _ 1 fun i hi ↦ (h i hi).2
  simp only [nsmul_one] at this
  linarith

/-- **The upper tail with the variance of the Bernoulli law.** If the mean of the
average of the `n` variables is at most `p` and `p ≥ 1 / 2`, then their sum is at least `n (p + ε)`
with probability at most `exp (-n ε² / (2 p (1 - p)))`. -/
theorem measureReal_sum_ge_le_exp_neg_sq_div (hind : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1)
    (hp : 1 / 2 ≤ p) (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * p) (hε : 0 ≤ ε) :
    μ.real {ω | s.card * (p + ε) ≤ ∑ i ∈ s, X i ω} ≤
      exp (-(s.card * ε ^ 2 / (2 * (p * (1 - p))))) := by
  have := hind.isProbabilityMeasure
  rcases le_or_gt 1 p with hp1 | hp1
  · refine measureReal_le_one.trans (one_le_exp (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos
      (by positivity) ?_)))
    nlinarith
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rcases le_or_gt (p + ε) 1 with h | h
  · simp only [mul_comm (s.card : ℝ) (p + ε)]
    refine (hind.measureReal_sum_ge_le_exp_klBin hX h01 (le_add_of_nonneg_right hε) h
      hmean).trans (exp_le_exp.2 (neg_le_neg ?_))
    have hk := sq_sub_div_le_klBin hp hp1 (le_add_of_nonneg_right hε) h
    rw [add_sub_cancel_left] at hk
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hk hn.le
  · refine ((measureReal_mono fun ω hω ↦ ?_).trans_eq (measureReal_lt_sum_eq_zero h01)).trans
      (exp_pos _).le
    exact (lt_mul_of_one_lt_right hn h).trans_le hω

/-- **The lower tail with the variance of the Bernoulli law.** If the mean of the
average of the `n` variables is at least `p` and `p ≤ 1 / 2`, then their sum is at most `n (p - ε)`
with probability at most `exp (-n ε² / (2 p (1 - p)))`. -/
theorem measureReal_sum_le_le_exp_neg_sq_div (hind : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1)
    (hp : p ≤ 1 / 2) (hmean : s.card * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) (hε : 0 ≤ ε) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ s.card * (p - ε)} ≤
      exp (-(s.card * ε ^ 2 / (2 * (p * (1 - p))))) := by
  have := hind.isProbabilityMeasure
  have hsum (Y : ι → ℝ) : ∑ i ∈ s, (1 - Y i) = s.card - ∑ i ∈ s, Y i := by
    simp [Finset.sum_sub_distrib]
  have h := (hind.comp (fun _ x ↦ 1 - x) fun _ ↦ measurable_const.sub
    measurable_id).measureReal_sum_ge_le_exp_neg_sq_div (p := 1 - p) (ε := ε)
    (fun i hi ↦ (hX i hi).const_sub 1)
    (fun i hi ↦ (h01 i hi).mono fun _ hω ↦ ⟨sub_nonneg.2 hω.2, sub_le_self 1 hω.1⟩)
    (by linarith) (by
      have hi (i) (hi : i ∈ s) : ∫ ω, (1 - X i ω) ∂μ = 1 - ∫ ω, X i ω ∂μ := by
        rw [integral_sub (integrable_const 1) (.of_mem_Icc 0 1 (hX i hi) (h01 i hi))]
        simp
      simp only [Function.comp_apply]
      rw [Finset.sum_congr rfl hi, hsum]
      linarith) hε
  rw [sub_sub_cancel, mul_comm (1 - p)] at h
  refine (measureReal_mono fun ω hω ↦ ?_).trans h
  simp only [mem_ofPred_eq, Function.comp_apply, hsum] at hω ⊢
  linarith

/-- **The upper tail of the square root of the sum.** If the mean of the average of the `n`
variables is at most `p`, then their sum `S` satisfies `√S ≥ √(n p) + √n ε` with probability at
most `exp (-2 n ε²)`. -/
theorem measureReal_sqrt_sum_ge_le (hind : iIndepFun X μ) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ p)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * p) (hε : 0 ≤ ε) :
    μ.real {ω | √(s.card * p) + √s.card * ε ≤ √(∑ i ∈ s, X i ω)} ≤
      exp (-(2 * s.card * ε ^ 2)) := by
  have := hind.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rcases hε.eq_or_lt with rfl | hε
  · simp
  have hq : 0 < √p + ε := by positivity
  have hset : {ω | √(s.card * p) + √s.card * ε ≤ √(∑ i ∈ s, X i ω)} ⊆
      {ω | (√p + ε) ^ 2 * s.card ≤ ∑ i ∈ s, X i ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [sqrt_mul hn.le, ← mul_add] at hω
    have h := (le_sqrt' (by positivity)).1 hω
    rwa [mul_pow, sq_sqrt hn.le, mul_comm] at h
  refine (measureReal_mono hset).trans ?_
  have hpq : p < (√p + ε) ^ 2 := by
    nlinarith [sq_sqrt hp, mul_nonneg (sqrt_nonneg p) hε.le]
  rcases le_or_gt ((√p + ε) ^ 2) 1 with h | h
  · rcases hp.eq_or_lt with rfl | hp
    · refine Eq.trans_le ?_ (exp_pos _).le
      rw [measureReal_def, TauCeti.Probability.measure_sum_ge_eq_zero_of_sum_integral_nonpos
        (fun i hi ↦ .of_mem_Icc 0 1 (hX i hi) (h01 i hi))
        (fun i hi ↦ (h01 i hi).mono fun _ hω ↦ hω.1) (by simpa using hmean) (by positivity),
        ENNReal.toReal_zero]
    refine (hind.measureReal_sum_ge_le_exp_klBin hX h01 hpq.le h hmean).trans
      (exp_le_exp.2 (neg_le_neg ?_))
    have hk := two_mul_sq_sqrt_sub_sqrt_le_klBin ⟨hp, hpq.trans_le h⟩ hpq.le h
    rw [sqrt_sq hq.le, add_sub_cancel_left] at hk
    nlinarith
  · refine ((measureReal_mono fun ω hω ↦ ?_).trans_eq (measureReal_lt_sum_eq_zero h01)).trans
      (exp_pos _).le
    exact (lt_mul_of_one_lt_left hn h).trans_le hω

/-- **The lower tail of the square root of the sum.** If the mean of the average of the `n`
variables is at least `p`, then their sum `S` satisfies `√S ≤ √(n p) - √n ε` with probability at
most `exp (-n ε²)`. -/
theorem measureReal_sqrt_sum_le_le (hind : iIndepFun X μ) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1)
    (hmean : s.card * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) (hε : 0 ≤ ε) :
    μ.real {ω | √(∑ i ∈ s, X i ω) ≤ √(s.card * p) - √s.card * ε} ≤
      exp (-(s.card * ε ^ 2)) := by
  have := hind.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rcases hε.eq_or_lt with rfl | hε
  · simp
  have hset : {ω | √(∑ i ∈ s, X i ω) ≤ √(s.card * p) - √s.card * ε} ⊆
      {ω | ε ≤ √p ∧ ∑ i ∈ s, X i ω ≤ (√p - ε) ^ 2 * s.card} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [sqrt_mul hn.le, ← mul_sub] at hω
    have h0 : ε ≤ √p := sub_nonneg.1
      (nonneg_of_mul_nonneg_right ((sqrt_nonneg _).trans hω) (sqrt_pos.2 hn))
    have h := (sqrt_le_left (mul_nonneg (sqrt_nonneg _) (sub_nonneg.2 h0))).1 hω
    rw [mul_pow, sq_sqrt hn.le, mul_comm] at h
    exact ⟨h0, h⟩
  refine (measureReal_mono hset).trans ?_
  rcases lt_or_ge (√p) ε with h | h
  · simp [h.not_ge, (exp_pos _).le]
  simp only [h, true_and]
  have hp : 0 < p := sqrt_pos.1 (hε.trans_le h)
  have hqp : (√p - ε) ^ 2 < p := by
    nlinarith [sq_sqrt hp.le, mul_pos hε (hε.trans_le h), mul_nonneg hε.le (sub_nonneg.2 h)]
  have hle : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * 1 := by
    rw [mul_one, ← nsmul_one]
    refine Finset.sum_le_card_nsmul s _ 1 fun i hi ↦ ?_
    refine (integral_mono_ae (.of_mem_Icc 0 1 (hX i hi) (h01 i hi)) (integrable_const 1)
      ((h01 i hi).mono fun _ hω ↦ hω.2)).trans_eq (by simp)
  rcases (le_of_mul_le_mul_left (hmean.trans hle) hn).eq_or_lt with rfl | hp1
  · refine Eq.trans_le ?_ (exp_pos _).le
    rw [measureReal_def, TauCeti.Probability.measure_sum_le_eq_zero_of_le_sum_integral
      (fun i hi ↦ (h01 i hi).mono fun _ hω ↦ hω.2) (by simpa using hmean)
      (mul_lt_of_lt_one_left hn hqp), ENNReal.toReal_zero]
  refine (hind.measureReal_sum_le_le_exp_klBin hX h01 (sq_nonneg _) hqp.le hmean).trans
    (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hn.le)))
  have hk := sq_sqrt_sub_sqrt_le_klBin ⟨sq_nonneg _, (hqp.trans hp1).le⟩ ⟨hp, hp1⟩
  rwa [sqrt_sq (sub_nonneg.2 h), sub_sub_cancel_left, neg_sq] at hk

end ProbabilityTheory.iIndepFun
