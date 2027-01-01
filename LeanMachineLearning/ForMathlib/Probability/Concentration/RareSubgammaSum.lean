/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.QuantileTail
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Sums of independent variables that are rarely positive

Let `W i` be `n` independent variables that are positive with probability at most `1 / n`, and let
`ℙ(W i > √(2 v t) + c t) ≤ exp (-t)` for `t > log n`. Although their sum `Z` has `n` terms, it
behaves like a single sub-gamma variable above the level `τ = √(2 v log n) + c log n`, which is the
typical size of the largest of `n` such variables. The reason is that `n` times the integral of a
monotone function of `W i` is at most the integral of this function of `τ + σ T`, where
`σ = c + √(v / (2 log n))` and `T` is an exponential variable.

The main example is `W i = X i 1{|X i| ≥ τ}` for independent sub-gamma variables `X i`. This is the
part that is removed when the `X i` are truncated at the level `τ`.

## Main results

* `ProbabilityTheory.integral_sum_le_of_measureReal_pos_le`: the mean of `Z` is at most `τ + σ`.
* `ProbabilityTheory.iIndepFun.integral_exp_mul_sum_le_of_measureReal_pos_le`: the logarithm of the
  moment generating function of `Z` is at most `exp (s τ) / (1 - s σ) - 1`.
* `ProbabilityTheory.iIndepFun.measureReal_le_sum_le_of_measureReal_pos_le`:
  `ℙ(Z ≥ t) ≤ 2 exp (-t / (4 τ))` for `n ≥ 3`.
* `ProbabilityTheory.iIndepFun.sum_indicator_le_of_measureReal_ge_le`: the three bounds for
  the sum of the `X i 1{|X i| ≥ τ}`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 12.14.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ι → Ω → ℝ}
  {v c : ℝ}

/-- The quantile bound is concave, so it lies below its tangent at `log n`. -/
private theorem sqrt_add_mul_le {l t : ℝ} (hv : 0 ≤ v) (hl : 0 < l) (ht : 0 ≤ t) :
    √(2 * v * (l + t)) + c * (l + t) ≤
      √(2 * v * l) + c * l + (c + √(v / (2 * l))) * t := by
  have h := sqrt_two_mul_mul_le hv hl (add_nonneg hl.le ht)
  have h1 := sqrt_div_two_mul_mul_self (v := v) hl
  linarith

/-- **Comparison of a rarely positive variable with an exponential variable.** -/
private theorem integrable_and_card_mul_integral_comp_posPart_le [IsProbabilityMeasure P]
    (hn : 1 < Fintype.card ι) {i : ι}
    (hW : AEMeasurable (W i) P) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h0 : P.real {ω | 0 < W i ω} ≤ (Fintype.card ι : ℝ)⁻¹)
    (htail : ∀ t, log (Fintype.card ι) < t →
      P.real {ω | √(2 * v * t) + c * t < W i ω} ≤ exp (-t))
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hφ0 : φ 0 = 0)
    (hi : Integrable (fun t ↦ φ (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι) +
      (c + √(v / (2 * log (Fintype.card ι)))) * t)) (expMeasure 1)) :
    Integrable (fun ω ↦ φ (max (W i ω) 0)) P ∧
      Fintype.card ι * ∫ ω, φ (max (W i ω) 0) ∂P ≤
        ∫ t, φ (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι) +
          (c + √(v / (2 * log (Fintype.card ι)))) * t) ∂expMeasure 1 := by
  have hl : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < Fintype.card ι := by positivity
  set n : ℝ := (Fintype.card ι : ℝ)
  set τ := √(2 * v * log n) + c * log n
  set σ := c + √(v / (2 * log n))
  have hφn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ φ x := hφ0 ▸ hφ hx
  have hφW (ω : Ω) : 0 ≤ φ (max (W i ω) 0) := hφn (le_max_right _ _)
  have hφm : AEStronglyMeasurable (fun ω ↦ φ (max (W i ω) 0)) P :=
    (hφ.measurable.comp_aemeasurable (hW.max aemeasurable_const)).aestronglyMeasurable
  have hφσ : ∀ᵐ t ∂expMeasure 1, 0 ≤ φ (τ + σ * t) :=
    (ae_pos_expMeasure 1).mono fun t ht ↦ hφn (by positivity)
  have key := lintegral_le_mul_lintegral_mul_exp_neg (μ := P) (W := fun ω ↦ φ (max (W i ω) 0))
    (h := fun t ↦ φ (τ + σ * t)) (A := (n⁻¹).toNNReal) hφm.aemeasurable
    (hφ.measurable.comp (by fun_prop)).aemeasurable (fun s hs ↦ ?_) fun t ht ↦ ?_
  · have hexp : ∫⁻ t in Ioi 0, ENNReal.ofReal (φ (τ + σ * t)) * ENNReal.ofReal (exp (-t)) =
        ∫⁻ t, ENNReal.ofReal (φ (τ + σ * t)) ∂expMeasure 1 := by
      have hpdf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
      have hm : Measurable fun t ↦ ENNReal.ofReal (φ (τ + σ * t)) :=
        (hφ.measurable.comp (by fun_prop)).ennreal_ofReal
      rw [expMeasure_eq_withDensity_restrict_Ioi,
        lintegral_withDensity_eq_lintegral_mul₀ hpdf.aemeasurable hm.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [Pi.mul_apply]
      rw [exponentialPDF_of_nonneg (mem_Ioi.1 ht).le, mul_comm, one_mul, one_mul]
    rw [hexp, ← ofReal_integral_eq_lintegral_ofReal hi hφσ, ← ENNReal.ofReal,
      ← ENNReal.ofReal_mul (by positivity)] at key
    have hint : Integrable (fun ω ↦ φ (max (W i ω) 0)) P :=
      ⟨hφm, (hasFiniteIntegral_iff_ofReal (.of_forall hφW)).2 (key.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hφW),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg_of_ae hφσ))] at key
    rwa [inv_mul_eq_div, le_div_iff₀' hn0] at key
  · refine (measure_mono fun ω hω ↦ ?_).trans
      ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal h0))
    by_contra hω0
    rw [mem_ofPred_eq, max_eq_right (not_lt.1 hω0), hφ0] at hω
    exact hs.not_gt hω
  · have h1 : exp (-(log n + t)) = n⁻¹ * exp (-t) := by
      rw [neg_add, exp_add, exp_neg, exp_log hn0]
    rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), ← h1]
    refine (measure_mono fun ω hω ↦ ?_).trans ((ofReal_measureReal
      (measure_ne_top _ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (htail (log n + t) (lt_add_of_pos_right _ ht))))
    have h2 := (sqrt_add_mul_le (c := c) hv hl (le_of_lt ht)).trans_lt (hφ.reflect_lt hω)
    exact (lt_max_iff.1 h2).resolve_right (by positivity : 0 ≤ _ + c * (log n + t)).not_gt

/-- The positive parts bound the sum. -/
private theorem sum_le_sum_posPart (ω : Ω) : ∑ i, W i ω ≤ ∑ i, max (W i ω) 0 :=
  Finset.sum_le_sum fun _ _ ↦ le_max_left _ _

/-- **The mean of a sum of rarely positive variables** (Boucheron, Lugosi and Massart, Exercise
12.14, first claim). Let `n ≥ 2` variables be positive with probability at most `1 / n`, with
`ℙ(W i > √(2 v t) + c t) ≤ exp (-t)` for `t > log n`. Then the mean of their sum is at most
`τ + c + √(v / (2 log n))`, where `τ = √(2 v log n) + c log n`. Independence is not needed. -/
theorem integral_sum_le_of_measureReal_pos_le [IsProbabilityMeasure P] (hn : 1 < Fintype.card ι)
    (hW : ∀ i, AEMeasurable (W i) P) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h0 : ∀ i, P.real {ω | 0 < W i ω} ≤ (Fintype.card ι : ℝ)⁻¹)
    (htail : ∀ i t, log (Fintype.card ι) < t →
      P.real {ω | √(2 * v * t) + c * t < W i ω} ≤ exp (-t)) :
    ∫ ω, ∑ i, W i ω ∂P ≤ √(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι) +
      (c + √(v / (2 * log (Fintype.card ι)))) := by
  have hl : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hn)
  have := isProbabilityMeasure_expMeasure one_pos
  have hT : Integrable (fun t : ℝ ↦ t) (expMeasure 1) := by
    simpa using integrable_pow_expMeasure (r := 1) 1
  have h (i : ι) := integrable_and_card_mul_integral_comp_posPart_le hn (hW i) hv hc (h0 i)
    (htail i) monotone_id rfl ((integrable_const _).add (hT.const_mul _))
  simp only [id_eq] at h
  have hb : ∫ t, (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι) +
      (c + √(v / (2 * log (Fintype.card ι)))) * t) ∂expMeasure 1 =
      √(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι) +
        (c + √(v / (2 * log (Fintype.card ι)))) := by
    rw [integral_add (integrable_const _) (hT.const_mul _), integral_const_mul,
      integral_id_expMeasure one_pos]
    simp
  by_cases hi : Integrable (fun ω ↦ ∑ i, W i ω) P
  · have hs := integrable_finsetSum Finset.univ fun i _ ↦ (h i).1
    refine (integral_mono hi hs fun ω ↦ sum_le_sum_posPart ω).trans ?_
    rw [integral_finsetSum _ fun i _ ↦ (h i).1]
    have hn0 : (0 : ℝ) < Fintype.card ι := by positivity
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
      (le_div_iff₀' hn0).2 ((h i).2.trans_eq hb)).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne']
  · rw [integral_undef hi]
    positivity

/-- The moment generating function of a sum of independent variables from those of the positive
parts. -/
private theorem iIndepFun.integrable_and_integral_exp_mul_sum_le (hind : iIndepFun W P)
    (hW : ∀ i, AEMeasurable (W i) P) {s a : ℝ} (hs : 0 ≤ s)
    (hexp : ∀ i, Integrable (fun ω ↦ exp (s * max (W i ω) 0)) P)
    (hmgf : ∀ i, mgf (fun ω ↦ max (W i ω) 0) P s ≤ exp (a / Fintype.card ι))
    (hn0 : (0 : ℝ) < Fintype.card ι) :
    Integrable (fun ω ↦ exp (s * ∑ i, W i ω)) P ∧ ∫ ω, exp (s * ∑ i, W i ω) ∂P ≤ exp a := by
  have := hind.isProbabilityMeasure
  have hind' : iIndepFun (fun i ω ↦ max (W i ω) 0) P :=
    hind.comp (fun _ x ↦ max x 0) fun _ ↦ by fun_prop
  have hm' (i : ι) : AEMeasurable (fun ω ↦ max (W i ω) 0) P := (hW i).max aemeasurable_const
  have hprod := hind'.mgf_sum₀ (t := s) hm' Finset.univ
  have hsum : Integrable (fun ω ↦ exp (s * ∑ i, max (W i ω) 0)) P := by
    by_contra hcon
    refine (Finset.prod_pos fun i _ ↦ mgf_pos (hexp i)).ne' (hprod.symm.trans (mgf_undef ?_))
    simpa only [Finset.sum_apply] using hcon
  have hle (ω : Ω) : exp (s * ∑ i, W i ω) ≤ exp (s * ∑ i, max (W i ω) 0) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_le_sum_posPart ω) hs)
  have hint : Integrable (fun ω ↦ exp (s * ∑ i, W i ω)) P :=
    hsum.mono' (by fun_prop) (.of_forall fun ω ↦ by
      rw [norm_of_nonneg (exp_pos _).le]
      exact hle ω)
  refine ⟨hint, (integral_mono hint hsum hle).trans ?_⟩
  simp only [mgf, Finset.sum_apply] at hprod hmgf
  rw [hprod]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun ω ↦ (exp_pos _).le)
    fun i _ ↦ hmgf i).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, ← exp_natCast_mul, mul_div_cancel₀ _ hn0.ne']

/-- **The moment generating function of a sum of independent rarely positive variables** (Boucheron,
Lugosi and Massart, Exercise 12.14, second claim). With the assumptions and the notation `τ` of
`integral_sum_le_of_measureReal_pos_le` and `σ = c + √(v / (2 log n))`, its logarithm is at most
`exp (s τ) / (1 - s σ) - 1` for `0 ≤ s < 1 / σ`. -/
theorem iIndepFun.integral_exp_mul_sum_le_of_measureReal_pos_le (hind : iIndepFun W P)
    (hn : 1 < Fintype.card ι) (hW : ∀ i, AEMeasurable (W i) P) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h0 : ∀ i, P.real {ω | 0 < W i ω} ≤ (Fintype.card ι : ℝ)⁻¹)
    (htail : ∀ i t, log (Fintype.card ι) < t →
      P.real {ω | √(2 * v * t) + c * t < W i ω} ≤ exp (-t)) {s : ℝ} (hs : 0 ≤ s)
    (hs1 : s * (c + √(v / (2 * log (Fintype.card ι)))) < 1) :
    Integrable (fun ω ↦ exp (s * ∑ i, W i ω)) P ∧ ∫ ω, exp (s * ∑ i, W i ω) ∂P ≤
      exp (exp (s * (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι))) /
        (1 - s * (c + √(v / (2 * log (Fintype.card ι))))) - 1) := by
  have := hind.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure one_pos
  have hn0 : (0 : ℝ) < Fintype.card ι := by positivity
  have hE : Integrable (fun t ↦ exp (s * (c + √(v / (2 * log (Fintype.card ι)))) * t))
      (expMeasure 1) := by
    have h : s * (c + √(v / (2 * log (Fintype.card ι)))) ∈ integrableExpSet id (expMeasure 1) := by
      rw [integrableExpSet_id_expMeasure one_pos]
      exact hs1
    exact h
  have hsplit (t : ℝ) : exp (s * (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι) +
      (c + √(v / (2 * log (Fintype.card ι)))) * t)) - 1 =
      exp (s * (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι))) *
        exp (s * (c + √(v / (2 * log (Fintype.card ι)))) * t) - 1 := by
    rw [← exp_add]
    congr 2
    ring
  have h (i : ι) := integrable_and_card_mul_integral_comp_posPart_le hn (hW i) hv hc (h0 i)
    (htail i) (φ := fun x ↦ exp (s * x) - 1)
    (fun x y hxy ↦ sub_le_sub_right (exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hs)) 1) (by simp)
    (((hE.const_mul _).sub (integrable_const 1)).congr (.of_forall fun t ↦ (hsplit t).symm))
  set a := exp (s * (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι))) /
    (1 - s * (c + √(v / (2 * log (Fintype.card ι))))) - 1
  have hb : ∫ t, (exp (s * (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι) +
      (c + √(v / (2 * log (Fintype.card ι)))) * t)) - 1) ∂expMeasure 1 = a := by
    simp only [hsplit]
    rw [integral_sub (hE.const_mul _) (integrable_const 1), integral_const_mul]
    have hm := mgf_id_expMeasure one_pos hs1
    simp only [mgf, id_eq] at hm
    rw [hm]
    simp only [integral_const, probReal_univ, one_smul, mul_one_div]
    rfl
  have hexp (i : ι) : Integrable (fun ω ↦ exp (s * max (W i ω) 0)) P :=
    ((h i).1.add (integrable_const 1)).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  have hmgf (i : ι) : mgf (fun ω ↦ max (W i ω) 0) P s ≤ exp (a / Fintype.card ι) := by
    have h1 := (h i).2.trans_eq hb
    rw [integral_sub (hexp i) (integrable_const 1), ← le_div_iff₀' hn0] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    rw [mgf]
    linarith [add_one_le_exp (a / Fintype.card ι)]
  exact hind.integrable_and_integral_exp_mul_sum_le hW hs hexp hmgf hn0

/-- The numerical estimate for the tail bound. -/
private theorem exp_exp_div_sub_one_le_two {x y : ℝ} (hx : x ≤ 1 / 4) (hy : y ≤ 1 / (4 * log 3)) :
    exp (exp x / (1 - y) - 1) ≤ 2 := by
  have h3 := log_three_gt_d9
  have h1 : 1 / (4 * log 3) ≤ 0.2276 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : exp x ≤ 1.2841 := by
    refine (exp_le_exp.2 hx).trans (le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) ?_)
    rw [← exp_natCast_mul]
    norm_num
    linarith [exp_one_lt_d9]
  rw [← le_log_iff_exp_le two_pos, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  have h4 := mul_le_mul (by linarith [log_two_gt_d9] : 1.693 ≤ log 2 + 1)
    (by linarith : 0.7724 ≤ 1 - y) (by norm_num) (by linarith [log_two_gt_d9])
  linarith

/-- **The tail of a sum of independent rarely positive variables** (Boucheron, Lugosi and Massart,
Exercise 12.14, third claim). With the assumptions and the notation `τ` of
`integral_sum_le_of_measureReal_pos_le`, and for at least three variables,
`ℙ(∑ W i ≥ t) ≤ 2 exp (-t / (4 τ))`. -/
theorem iIndepFun.measureReal_le_sum_le_of_measureReal_pos_le (hind : iIndepFun W P)
    (hn : 3 ≤ Fintype.card ι) (hW : ∀ i, AEMeasurable (W i) P) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h0 : ∀ i, P.real {ω | 0 < W i ω} ≤ (Fintype.card ι : ℝ)⁻¹)
    (htail : ∀ i t, log (Fintype.card ι) < t →
      P.real {ω | √(2 * v * t) + c * t < W i ω} ≤ exp (-t)) (t : ℝ) :
    P.real {ω | t ≤ ∑ i, W i ω} ≤
      2 * exp (-(t / (4 * (√(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι))))) := by
  have := hind.isProbabilityMeasure
  have hl3 : log 3 ≤ log (Fintype.card ι) := log_le_log three_pos (by exact_mod_cast hn)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hl : 0 < log (Fintype.card ι) := h3.trans_le hl3
  have hmgf (s : ℝ) := hind.integral_exp_mul_sum_le_of_measureReal_pos_le (by lia) hW hv hc h0
    htail (s := s)
  set l := log (Fintype.card ι)
  set τ := √(2 * v * l) + c * l with hτ
  have hτ0 : 0 ≤ τ := by positivity
  rcases hτ0.eq_or_lt with h | hτ1
  · rw [← h]
    simpa using measureReal_le_one.trans one_le_two
  have hσ : l * (c + √(v / (2 * l))) ≤ τ := by
    rw [hτ, mul_comm, add_mul, sqrt_div_two_mul_mul_self hl]
    linarith [sqrt_nonneg (2 * v * l)]
  have hs1 : 1 / (4 * τ) * (c + √(v / (2 * l))) ≤ 1 / (4 * log 3) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hl3 (by positivity : 0 ≤ c + √(v / (2 * l)))
    linarith
  have hlt : 1 / (4 * log 3) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [log_three_gt_d9]
  obtain ⟨hi, hle⟩ := hmgf (1 / (4 * τ)) (by positivity) (hs1.trans_lt hlt)
  refine (measure_ge_le_exp_mul_mgf t (by positivity) hi).trans ?_
  have he : -(1 / (4 * τ)) * t = -(t / (4 * τ)) := by ring
  rw [he, mul_comm]
  refine mul_le_mul_of_nonneg_right (hle.trans (exp_exp_div_sub_one_le_two (le_of_eq ?_) hs1))
    (exp_pos _).le
  field_simp

/-- **Sums of the large values of independent sub-gamma variables** (Boucheron, Lugosi and Massart,
Exercise 12.14). Let `X i`, for `n ≥ 2` indices `i`, be independent with
`ℙ(X i ≥ √(2 v t) + c t) ≤ exp (-t)` for `t ≥ log n`, and let `τ = √(2 v log n) + c log n` and
`σ = c + √(v / (2 log n))`. For `Z = ∑ i, X i 1{|X i| ≥ τ}`:
* the mean of `Z` is at most `τ + σ`;
* `log 𝔼 exp (s Z) ≤ exp (s τ) / (1 - s σ) - 1` for `0 ≤ s < 1 / σ`;
* `ℙ(Z ≥ t) ≤ 2 exp (-t / (4 τ))` if `n ≥ 3`.

Neither centered variables nor a bound of the lower tails are needed. -/
theorem iIndepFun.sum_indicator_le_of_measureReal_ge_le {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hn : 1 < Fintype.card ι) (hXm : ∀ i, AEMeasurable (X i) P) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (htail : ∀ i t, log (Fintype.card ι) ≤ t →
      P.real {ω | √(2 * v * t) + c * t ≤ X i ω} ≤ exp (-t)) {τ σ : ℝ}
    (hτ : τ = √(2 * v * log (Fintype.card ι)) + c * log (Fintype.card ι))
    (hσ : σ = c + √(v / (2 * log (Fintype.card ι)))) :
    ∫ ω, ∑ i, {ω | τ ≤ |X i ω|}.indicator (X i) ω ∂P ≤ τ + σ ∧
      (∀ s, 0 ≤ s → s * σ < 1 →
        Integrable (fun ω ↦ exp (s * ∑ i, {ω | τ ≤ |X i ω|}.indicator (X i) ω)) P ∧
        ∫ ω, exp (s * ∑ i, {ω | τ ≤ |X i ω|}.indicator (X i) ω) ∂P ≤
          exp (exp (s * τ) / (1 - s * σ) - 1)) ∧
      (3 ≤ Fintype.card ι → ∀ t, P.real {ω | t ≤ ∑ i, {ω | τ ≤ |X i ω|}.indicator (X i) ω} ≤
        2 * exp (-(t / (4 * τ)))) := by
  have := hX.isProbabilityMeasure
  have hn0 : (0 : ℝ) < Fintype.card ι := by positivity
  have hl : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hn)
  have hgm : Measurable ({x : ℝ | τ ≤ |x|}.indicator id) :=
    measurable_id.indicator (measurableSet_le measurable_const (by fun_prop))
  have hind : iIndepFun (fun i ω ↦ {ω | τ ≤ |X i ω|}.indicator (X i) ω) P :=
    hX.comp (fun _ ↦ {x : ℝ | τ ≤ |x|}.indicator id) fun _ ↦ hgm
  have hm (i : ι) : AEMeasurable (fun ω ↦ {ω | τ ≤ |X i ω|}.indicator (X i) ω) P :=
    hgm.comp_aemeasurable (hXm i)
  have hpos {i : ι} {ω : Ω} {y : ℝ} (hy : 0 ≤ y)
      (h : y < {ω | τ ≤ |X i ω|}.indicator (X i) ω) : τ ≤ X i ω ∧ y < X i ω := by
    by_cases hω : τ ≤ |X i ω|
    · rw [indicator_of_mem (s := {ω | τ ≤ |X i ω|}) hω] at h
      exact ⟨by rwa [abs_of_pos (hy.trans_lt h)] at hω, h⟩
    · rw [indicator_of_notMem (s := {ω | τ ≤ |X i ω|}) hω] at h
      exact absurd h hy.not_gt
  have h0 (i : ι) : P.real {ω | 0 < {ω | τ ≤ |X i ω|}.indicator (X i) ω} ≤
      (Fintype.card ι : ℝ)⁻¹ := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans ((htail i _ le_rfl).trans_eq ?_)
    · exact hτ.symm.trans_le (hpos le_rfl hω).1
    · rw [exp_neg, exp_log hn0]
  have ht (i : ι) (t : ℝ) (ht : log (Fintype.card ι) < t) :
      P.real {ω | √(2 * v * t) + c * t < {ω | τ ≤ |X i ω|}.indicator (X i) ω} ≤ exp (-t) := by
    have ht0 := hl.trans ht
    exact (measureReal_mono fun ω hω ↦ (hpos (by positivity) hω).2.le).trans (htail i t ht.le)
  subst hτ hσ
  exact ⟨integral_sum_le_of_measureReal_pos_le hn hm hv hc h0 ht,
    fun s hs hs1 ↦ hind.integral_exp_mul_sum_le_of_measureReal_pos_le hn hm hv hc h0 ht hs hs1,
    fun hn3 t ↦ hind.measureReal_le_sum_le_of_measureReal_pos_le hn3 hm hv hc h0 ht t⟩

end ProbabilityTheory
