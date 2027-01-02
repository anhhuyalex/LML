/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AbsoluteMaximumTail
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.TailComparison

/-!
# The mean of the largest absolute value of standard Gaussian variables

The mean of the largest absolute value of `n ≥ 2` pairwise independent standard Gaussian variables
is at most `√(2 log n)`. The bound from the moment generating function is `√(2 log (2 n))`.

Let `λ = φ / (1 - Φ)` be the hazard rate, and let `u` be the level with `2 n (1 - Φ u) = 1`. The
union bound gives the mean at most `λ u`, without independence. By a theorem of Latała and
Oleszkiewicz the function `λ ^ 2 + 2 log (1 - Φ)` is decreasing. So `λ u ≤ √(2 log n)` holds for all
`n ≥ 4` if it holds for `n = 4`. For `n = 2` and `n = 3` the union bound is too large. There the
mean for `n = 2` is computed, and the largest of three numbers is estimated by the largest of two.

## Main results

* `ProbabilityTheory.gaussianHazard_le_sqrt_two_mul_log`: the hazard rate at the level `u`.
* `ProbabilityTheory.IndepFun.integral_max_abs_gaussianReal`: two independent centered variables.
* `ProbabilityTheory.integral_iSup_abs_le_sqrt_two_mul_log_of_four_le`,
  `ProbabilityTheory.integral_iSup_abs_le_sqrt_two_mul_log`: the bound `√(2 log n)`.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 11.15.
-/

open MeasureTheory Real Set TauCeti.Probability
open scoped NNReal

public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- The standard Gaussian upper tail at `1.145` is at least `1 / 8`. -/
private theorem one_div_eight_le_one_sub_cdf : 1 / 8 ≤ 1 - cdf (gaussianReal 0 1) (229 / 200) := by
  have h := cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one (r := 229 / 200)
    (by norm_num) (by norm_num) 2
  have hpi : 2.5066 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by nlinarith [pi_gt_d6])
  have h2 : 229 / 200 / √(2 * π) ≤ 229 / 200 / 2.5066 := by gcongr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h h2 ⊢
  linarith

/-- The standard Gaussian density at `1.145` is at most `0.2075`. -/
private theorem gaussianPDFReal_le : gaussianPDFReal 0 1 (229 / 200) ≤ 0.2075 := by
  have hpi : 2.5066 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by nlinarith [pi_gt_d6])
  have he : rexp (-(229 / 200) ^ 2 / 2) ≤ 0.52 := by
    rw [show -(229 / 200 : ℝ) ^ 2 / 2 = -(52441 / 80000) by norm_num, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The hazard rate at a high level**: if `n ≥ 4` and `2 n (1 - Φ t) = 1`, then the hazard rate of
the standard Gaussian law at `t` is at most `√(2 log n)`. -/
theorem gaussianHazard_le_sqrt_two_mul_log {t n : ℝ} (hn : 4 ≤ n)
    (ht : 2 * n * (1 - cdf (gaussianReal 0 1) t) = 1) : gaussianHazard t ≤ √(2 * log n) := by
  have hv : (7 / 8 : ℝ) ∈ Ioo 0 1 := by norm_num
  set s := (gaussianReal 0 1).quantile (7 / 8) with hs
  have hsc : cdf (gaussianReal 0 1) s = 7 / 8 := cdf_quantile_gaussianReal 0 one_ne_zero hv
  have hmono := strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero
  have hxs : 229 / 200 ≤ s := hmono.le_iff_le.1 (by linarith [one_div_eight_le_one_sub_cdf])
  have hT : 1 - cdf (gaussianReal 0 1) t = 1 / (2 * n) := by field_simp; linarith
  have hst : s ≤ t := hmono.le_iff_le.1 (by
    have : 1 / (2 * n) ≤ 1 / (2 * 4) := by gcongr
    linarith)
  have h := gaussianHazard_sq_sub_le_two_mul_log (C := n / 4) hst
    (by rw [hT, hsc]; apply le_of_eq; field_simp; norm_num)
  have h4 : gaussianHazard s ≤ 1.66 := by
    rw [gaussianHazard_def, hsc]
    have := (antitoneOn_gaussianPDFReal 0 1 (by norm_num : (229 / 200 : ℝ) ∈ Ici 0)
      (mem_Ici.2 ((by norm_num : (0 : ℝ) ≤ 229 / 200).trans hxs)) hxs).trans
      gaussianPDFReal_le
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hl : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  rw [log_div (by linarith) (by norm_num), hl] at h
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [log_two_gt_d9, gaussianHazard_pos s]

/-- **The mean of the larger absolute value of two independent centered Gaussian variables** with
variances `v` and `w` is `√(2 (v + w) / π)`. -/
theorem IndepFun.integral_max_abs_gaussianReal {X Y : Ω → ℝ} {v w : ℝ≥0} (hi : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 w) P) :
    ∫ ω, max |X ω| |Y ω| ∂P = √(2 * (v + w) / π) := by
  have h1 : HasLaw (fun ω ↦ X ω + Y ω) (gaussianReal 0 (v + w)) P :=
    ⟨hX.aemeasurable.add hY.aemeasurable, by
      simpa only [add_zero, Pi.add_def] using gaussianReal_add_gaussianReal_of_indepFun hi hX hY⟩
  have h2 : HasLaw (fun ω ↦ X ω - Y ω) (gaussianReal 0 (v + w)) P := by
    refine ⟨hX.aemeasurable.sub hY.aemeasurable, ?_⟩
    simpa only [sub_eq_add_neg, Pi.add_def, Pi.neg_def, neg_zero, add_zero] using
      gaussianReal_add_gaussianReal_of_indepFun hi.neg_right hX (gaussianReal_neg hY)
  have a1 := h1.integral_abs_sub_gaussianReal
  have a2 := h2.integral_abs_sub_gaussianReal
  simp only [sub_zero, NNReal.coe_add] at a1 a2
  have he (a b : ℝ) : max |a| |b| = (|a + b| + |a - b|) / 2 := by
    rcases abs_cases a with h | h <;> rcases abs_cases b with h' | h' <;>
      rcases abs_cases (a + b) with h1 | h1 <;> rcases abs_cases (a - b) with h2 | h2 <;>
      rcases max_cases |a| |b| with h3 | h3 <;> linarith
  simp only [he]
  rw [integral_div, integral_add (h1.integrable IsGaussian.integrable_id).abs
    (h2.integrable IsGaussian.integrable_id).abs]
  simp only [a1, a2, add_self_div_two]

/-- **The mean of the largest absolute value of `n ≥ 4` standard Gaussian variables** is at most
`√(2 log n)`. The variables may be dependent. -/
theorem integral_iSup_abs_le_sqrt_two_mul_log_of_four_le [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hn : 4 ≤ Fintype.card ι) :
    ∫ ω, ⨆ i, |X i ω| ∂P ≤ √(2 * log (Fintype.card ι)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by lia)
  have hn' : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hv : 1 - 1 / (2 * Fintype.card ι : ℝ) ∈ Ioo 0 1 :=
    ⟨sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith)), sub_lt_self 1 (by positivity)⟩
  set t := (gaussianReal 0 1).quantile (1 - 1 / (2 * Fintype.card ι : ℝ))
  have ht : 2 * Fintype.card ι * (1 - cdf (gaussianReal 0 1) t) = 1 := by
    rw [cdf_quantile_gaussianReal 0 one_ne_zero hv, sub_sub_cancel]
    field_simp
  have ht0 : 0 ≤ t := (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.1 (by
    rw [cdf_quantile_gaussianReal 0 one_ne_zero hv, cdf_gaussianReal_self 0 one_ne_zero]
    have : 1 / (2 * Fintype.card ι : ℝ) ≤ 1 / (2 * 4) := by gcongr
    linarith)
  have h := integral_iSup_abs_le_add_gaussianHazard_sub hX ht0
  rw [ht, one_mul, add_sub_cancel] at h
  exact h.trans (gaussianHazard_le_sqrt_two_mul_log hn' ht)

/-- The bound `√(2 log n)` for `n = 2`. -/
private theorem integral_iSup_abs_le_sqrt_two_mul_log_of_card_eq_two
    {X : ι → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (h : Fintype.card ι = 2) :
    ∫ ω, ⨆ i, |X i ω| ∂P ≤ √(2 * log (Fintype.card ι)) := by
  classical
  have hi (i : ι) : Integrable (fun ω ↦ |X i ω|) P :=
    ((hX i).integrable IsGaussian.integrable_id).abs
  have hm (i j : ι) (hij : i ≠ j) : ∫ ω, max |X i ω| |X j ω| ∂P = √(2 * (1 + 1) / π) := by
    simpa using (hind hij).integral_max_abs_gaussianReal (hX i) (hX j)
  have hs : Integrable (fun ω ↦ ⨆ i, |X i ω|) P := integrable_iSup_of_finite hi
  obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h)
  have hmij : Integrable (fun ω ↦ max |X i ω| |X j ω|) P := (hi i).sup (hi j)
  have hle (ω : Ω) : ⨆ i, |X i ω| ≤ max |X i ω| |X j ω| := by
    have : Nonempty ι := ⟨i⟩
    refine ciSup_le fun k ↦ ?_
    have hk : k ∈ ({i, j} : Finset ι) := hu ▸ Finset.mem_univ k
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact le_max_left _ _
    · rw [Finset.mem_singleton.1 hk]
      exact le_max_right _ _
  refine (integral_mono hs hmij hle).trans ?_
  rw [hm i j hij, h]
  apply sqrt_le_sqrt
  rw [div_le_iff₀ pi_pos]
  push_cast
  nlinarith [pi_gt_three, log_two_gt_d9]

/-- The bound `√(2 log n)` for `n = 3`. -/
private theorem integral_iSup_abs_le_sqrt_two_mul_log_of_card_eq_three
    {X : ι → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (h : Fintype.card ι = 3) :
    ∫ ω, ⨆ i, |X i ω| ∂P ≤ √(2 * log (Fintype.card ι)) := by
  classical
  have hi (i : ι) : Integrable (fun ω ↦ |X i ω|) P :=
    ((hX i).integrable IsGaussian.integrable_id).abs
  have hm (i j : ι) (hij : i ≠ j) : ∫ ω, max |X i ω| |X j ω| ∂P = √(2 * (1 + 1) / π) := by
    simpa using (hind hij).integral_max_abs_gaussianReal (hX i) (hX j)
  have hs : Integrable (fun ω ↦ ⨆ i, |X i ω|) P := integrable_iSup_of_finite hi
  have h1 (i : ι) : ∫ ω, |X i ω| ∂P = √(2 / π) := by
    simpa using (hX i).integral_abs_sub_gaussianReal
  have hmi (i j : ι) : Integrable (fun ω ↦ max |X i ω| |X j ω|) P := (hi i).sup (hi j)
  have h22 : √(2 * (1 + 1) / π) = √2 * √(2 / π) := by
    rw [← sqrt_mul zero_le_two]; ring_nf
  have h8 := sqrt_two_div_pi_gt_d6
  have h9 := sqrt_two_div_pi_lt_d6
  have hq : √2 ≤ 1.4143 := sqrt_le_iff.2 (by norm_num)
  obtain ⟨i, j, k, hij, hik, hjk, hu⟩ := Finset.card_eq_three.1 (Finset.card_univ.trans h)
  have hle (ω : Ω) : ⨆ i, |X i ω| ≤ 2 / 3 * (max |X i ω| |X j ω| + max |X i ω| |X k ω| +
      max |X j ω| |X k ω|) - (|X i ω| + |X j ω| + |X k ω|) / 3 := by
    have : Nonempty ι := ⟨i⟩
    refine ciSup_le fun l ↦ ?_
    have hl : l ∈ ({i, j, k} : Finset ι) := hu ▸ Finset.mem_univ l
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    have a1 := le_max_left |X i ω| |X j ω|
    have a2 := le_max_right |X i ω| |X j ω|
    have a3 := le_max_left |X i ω| |X k ω|
    have a4 := le_max_right |X i ω| |X k ω|
    have a5 := le_max_left |X j ω| |X k ω|
    have a6 := le_max_right |X j ω| |X k ω|
    rcases hl with rfl | rfl | rfl <;> linarith
  have hA := (((hmi i j).fun_add (hmi i k)).fun_add (hmi j k)).const_mul (2 / 3)
  have hB := (((hi i).fun_add (hi j)).fun_add (hi k)).div_const 3
  refine (integral_mono hs (hA.sub hB) hle).trans ?_
  have hmean : ∫ ω, (max |X i ω| |X j ω| + max |X i ω| |X k ω| + max |X j ω| |X k ω|) ∂P =
      3 * (√2 * √(2 / π)) := by
    rw [integral_add ((hmi i j).fun_add (hmi i k)) (hmi j k), integral_add (hmi i j) (hmi i k)]
    simp only [hm i j hij, hm i k hik, hm j k hjk, h22]
    ring
  have hmean' : ∫ ω, (|X i ω| + |X j ω| + |X k ω|) ∂P = 3 * √(2 / π) := by
    rw [integral_add ((hi i).fun_add (hi j)) (hi k), integral_add (hi i) (hi j)]
    simp only [h1]
    ring
  rw [integral_sub' hA hB, integral_const_mul, integral_div]
  rw [hmean, hmean', h]
  refine le_trans (b := 1.46) ?_ (le_sqrt_of_sq_le ?_)
  · nlinarith [sqrt_nonneg 2]
  · push_cast
    linarith [log_three_gt_d9]

/-- **The mean of the largest absolute value of `n ≥ 2` standard Gaussian variables**, which are
pairwise independent, is at most `√(2 log n)`. For `n = 1` this is false: the right-hand side
is `0`. -/
theorem integral_iSup_abs_le_sqrt_two_mul_log [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (hn : 2 ≤ Fintype.card ι) :
    ∫ ω, ⨆ i, |X i ω| ∂P ≤ √(2 * log (Fintype.card ι)) := by
  rcases le_or_gt 4 (Fintype.card ι) with h4 | h4
  · exact integral_iSup_abs_le_sqrt_two_mul_log_of_four_le hX h4
  obtain h | h : Fintype.card ι = 2 ∨ Fintype.card ι = 3 := by lia
  · exact integral_iSup_abs_le_sqrt_two_mul_log_of_card_eq_two hX hind h
  · exact integral_iSup_abs_le_sqrt_two_mul_log_of_card_eq_three hX hind h

end ProbabilityTheory
