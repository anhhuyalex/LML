/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.KearnsSaul
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialLpNorm
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Khinchine's inequality for unbalanced Bernoulli variables

Let `Y i` be independent variables with values in `Bool`, such that both values have probability at
least `p`, and let `Z = ∑ i, (f i (Y i) - E f i (Y i))`. This file compares the `Lʳ` norm of `Z`
with its `L²` norm. The laws of the variables may be different, and the constants depend only on `p`
and `r`. For small `p` the constants are much better than those from Hoeffding's lemma.

The first step is the variance proxy of Kearns and Saul. It gives a bound of order `√r` which is
sharp for `r ≥ log (1 / p)`. For smaller `r` we interpolate between the exponents `2` and
`log (1 / p)`.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_bool`: the variance proxy of one variable.
* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_sum_bool`: the variance proxy of `Z`.
* `ProbabilityTheory.iIndepFun.lpNorm_sum_bool_le_sqrt_mul`: the bound for all `r ≥ 2`.
* `ProbabilityTheory.iIndepFun.lpNorm_sum_bool_le_rpow_mul`: the bound for `r ≤ log (1 / p)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 14.7. The book deduces it from Theorem 14.9 and cites K. Oleszkiewicz (2003).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- **The variance proxy of Kearns and Saul** for a centered function of a Bernoulli variable. -/
theorem hasSubgaussianMGF_sub_integral_bool (π : Measure Bool)
    [IsProbabilityMeasure π] (f : Bool → ℝ) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂π)
      (Real.toNNReal (Real.twoPointConstant (π.real {true}) / 2 * (f true - f false) ^ 2)) π := by
  have h0 : 0 ≤ π.real {true} := measureReal_nonneg
  have h1 : π.real {true} ≤ 1 := measureReal_le_one
  have hf : π.real {false} = 1 - π.real {true} := by
    linarith [probReal_singleton_true_eq_one_sub (μ := π)]
  refine ⟨fun t ↦ .of_finite, fun t ↦ ?_⟩
  have h := Real.mul_exp_add_mul_exp_le_exp_twoPointConstant h0 h1 (t * (f true - f false))
  rw [Real.coe_toNNReal _ (mul_nonneg
    (div_nonneg (Real.twoPointConstant_nonneg h0 h1) zero_le_two) (sq_nonneg _))]
  simp only [mgf, integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, hf]
  convert h using 2 <;> ring_nf

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]
  {Y : ι → Ω → Bool} {π : ι → Measure Bool} {p r : ℝ}

/-- The `L²` norm of a sum of independent centered functions of Bernoulli variables. -/
theorem iIndepFun.sq_lpNorm_two_sum_bool (hY : iIndepFun Y P)
    (hl : ∀ i, HasLaw (Y i) (π i) P) (f : ι → Bool → ℝ) :
    lpNorm (fun ω ↦ ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i)) 2 P ^ 2 = ∑ i, Var[f i; π i] := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hπP (i : ι) : IsProbabilityMeasure (π i) := (hl i).isProbabilityMeasure_iff.1 hP
  have hm (i : ι) : MemLp (fun ω ↦ f i (Y i ω)) 2 P := (hl i).memLp_comp .of_discrete
  have hm' (i : ι) : MemLp (fun ω ↦ f i (Y i ω) - ∫ y, f i y ∂π i) 2 P :=
    (hm i).sub (memLp_const _)
  have hind : iIndepFun (fun i ω ↦ f i (Y i ω) - ∫ y, f i y ∂π i) P :=
    hY.comp (fun i b ↦ f i b - ∫ y, f i y ∂π i) fun _ ↦ .of_discrete
  have h0 : ∫ ω, ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i) ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hm' i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_sub ((hm i).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact sub_eq_zero.2 ((hl i).integral_comp .of_discrete)
  rw [sq_lpNorm_two_eq_integral_norm_sq (memLp_finsetSum _ fun i _ ↦ hm' i).aestronglyMeasurable]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← variance_of_integral_eq_zero (memLp_finsetSum _ fun i _ ↦ hm' i).aemeasurable h0]
  have h := IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hm' i)
    fun i _ j _ hij ↦ hind.indepFun hij
  refine (Eq.trans (by congr 1; ext; simp) h).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [variance_sub_const (hm i).aestronglyMeasurable, (hl i).variance_fun_comp .of_discrete]

/-- **The variance proxy is a multiple of the variance**: a sum of independent centered functions of
Bernoulli variables is sub-Gaussian with the proxy `Var / (2 p log (1 / p))`, if both values of each
variable have probability at least `p`. -/
theorem iIndepFun.hasSubgaussianMGF_sum_bool (hY : iIndepFun Y P)
    (hl : ∀ i, HasLaw (Y i) (π i) P) (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hπ : ∀ i, (π i).real {true} ∈ Icc p (1 - p)) (f : ι → Bool → ℝ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i))
      (Real.toNNReal ((∑ i, Var[f i; π i]) / (2 * Real.negMulLog p))) P := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hπP (i : ι) : IsProbabilityMeasure (π i) := (hl i).isProbabilityMeasure_iff.1 hP
  have hind : iIndepFun (fun i ω ↦ f i (Y i ω) - ∫ y, f i y ∂π i) P :=
    hY.comp (fun i b ↦ f i b - ∫ y, f i y ∂π i) fun _ ↦ .of_discrete
  have hs (i : ι) : HasSubgaussianMGF (fun ω ↦ f i (Y i ω) - ∫ y, f i y ∂π i)
      (Real.toNNReal (Var[f i; π i] / (2 * Real.negMulLog p))) P := by
    have h := hasSubgaussianMGF_sub_integral_bool (π i) (f i)
    rw [← (hl i).map_eq] at h
    have h' := h.of_map (hl i).aemeasurable
    rw [(hl i).map_eq] at h'
    refine h'.mono (Real.toNNReal_le_toNNReal ?_)
    have hc := Real.twoPointConstant_le_mul_one_sub_div hp0 hp (hπ i)
    have hq : (π i).real {false} = 1 - (π i).real {true} := by
      linarith [probReal_singleton_true_eq_one_sub (μ := π i)]
    rw [Measure.variance_bool, hq]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc zero_le_two)
      (sq_nonneg _)).trans_eq ?_
    ring
  refine (HasSubgaussianMGF.sum_of_iIndepFun hind fun i _ ↦ hs i).mono ?_
  rw [Finset.sum_div, Real.toNNReal_sum_of_nonneg fun i _ ↦
    div_nonneg (variance_nonneg _ _) (mul_nonneg zero_le_two
      (Real.negMulLog_nonneg hp0.le (by linarith)))]

/-- **Khinchine's inequality for unbalanced Bernoulli variables** (Boucheron, Lugosi and Massart,
Exercise 14.7, for large `r`): `‖Z‖_r ≤ √(r / (2 p log (1 / p))) ‖Z‖₂` for every `r ≥ 2`. -/
theorem iIndepFun.lpNorm_sum_bool_le_sqrt_mul (hY : iIndepFun Y P)
    (hl : ∀ i, HasLaw (Y i) (π i) P) (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hπ : ∀ i, (π i).real {true} ∈ Icc p (1 - p)) (hr : 2 ≤ r) (f : ι → Bool → ℝ) :
    lpNorm (fun ω ↦ ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i)) (ENNReal.ofReal r) P ≤
      √(r / (2 * Real.negMulLog p)) *
        lpNorm (fun ω ↦ ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i)) 2 P := by
  have hs := hY.hasSubgaussianMGF_sum_bool hl hp0 hp hπ f
  have hN : 0 ≤ Real.negMulLog p := Real.negMulLog_nonneg hp0.le (by linarith)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs.eLpNorm_le hr)
  rw [toReal_eLpNorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ← hY.sq_lpNorm_two_sum_bool hl, Real.coe_toNNReal _ (by positivity)] at h
  refine h.trans_eq ?_
  rw [mul_div_left_comm, mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq lpNorm_nonneg]

/-- **Khinchine's inequality for unbalanced Bernoulli variables** (Boucheron, Lugosi and Massart,
Exercise 14.7, for small `r`): `‖Z‖_r ≤ (e / √2) (1 / p) ^ (1 / 2 - 1 / r) ‖Z‖₂` for
`2 ≤ r ≤ log (1 / p)`. -/
theorem iIndepFun.lpNorm_sum_bool_le_rpow_mul (hY : iIndepFun Y P)
    (hl : ∀ i, HasLaw (Y i) (π i) P) (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hπ : ∀ i, (π i).real {true} ∈ Icc p (1 - p)) (hr : 2 ≤ r) (hrp : r ≤ Real.log (1 / p))
    (f : ι → Bool → ℝ) :
    lpNorm (fun ω ↦ ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i)) (ENNReal.ofReal r) P ≤
      Real.exp 1 / √2 * (1 / p) ^ (1 / 2 - 1 / r) *
        lpNorm (fun ω ↦ ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i)) 2 P := by
  have hL : 2 ≤ Real.log (1 / p) := hr.trans hrp
  have hmem (q : ℝ) (hq : 2 ≤ q) :
      MemLp (fun ω ↦ ∑ i, (f i (Y i ω) - ∫ y, f i y ∂π i)) (ENNReal.ofReal q) P :=
    have h := hY.hasSubgaussianMGF_sum_bool hl hp0 hp hπ f
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (by linarith))).2
      ((h.eLpNorm_le hq).trans_lt ENNReal.ofReal_lt_top)
  have hA : 1 ≤ 1 / √2 * Real.exp 1 := by
    rw [one_div_mul_eq_div, one_le_div (by positivity), Real.sqrt_le_left (Real.exp_nonneg 1)]
    nlinarith [Real.add_one_le_exp 1]
  have h := lpNorm_le_mul_exp_mul_of_lpNorm_le (by simpa using hmem 2 le_rfl) (hmem _ hL) hr hrp hA
    ((hY.lpNorm_sum_bool_le_sqrt_mul hl hp0 hp hπ hL f).trans_eq ?_)
  · rwa [one_div_mul_eq_div, ← Real.rpow_def_of_pos (one_div_pos.2 hp0)] at h
  · have h1 : Real.log (1 / p) / (2 * Real.negMulLog p) = 1 / 2 * (1 / p) := by
      rw [Real.negMulLog, one_div p, Real.log_inv]
      have : Real.log p ≠ 0 := by
        rw [one_div, Real.log_inv] at hL
        linarith
      field_simp
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one]
    rw [Real.sqrt_one, Real.exp_half, Real.exp_log (one_div_pos.2 hp0)]

end ProbabilityTheory
