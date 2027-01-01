/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Concentration.NormIndependentCoordinates
import LeanMachineLearning.ForMathlib.Probability.Concentration.WeakWimpyVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.CenteredSupremumMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# Moments of the largest absolute value of an empirical process

Let `Z = ⨆ t, |∑ i, f i t (x i)|` for independent `x i` and a countable family of centered
functions with envelopes `F i`, let `v` be at least the wimpy variance, and let
`M = max_i F i (x i)`. For real `q ≥ 2` and `κ = 1.271`, this file proves

`‖Z‖_q ≤ 2 𝔼 Z + 2 √(2 κ q v) + 12 κ q ‖M‖_q + 2 √(κ q) ‖M‖_2`.

The upper deviation of `Z` is bounded by the weak and the wimpy variance. The weak variance is at
most `16 ‖M‖_2 𝔼 Z + v + 4 / 3 ‖M‖_2 ^ 2`, and the inequality of the means separates the product.

## Main results

* `ProbabilityTheory.eLpNorm_iSup_abs_sum_le_of_centered`: the inequality above.
* `ProbabilityTheory.eLpNorm_iSup_abs_sum_le_mul`: `‖Z‖_q ≤ 8 q 𝔼 Z + 20 q ‖M‖_q`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), second bound of Theorem 15.14, there with the constants `20` and `4` in place of `12` and
  `2`, and Exercise 11.18.
-/

open MeasureTheory Set TauCeti
open scoped ENNReal

public section

namespace ProbabilityTheory

/-- The numerical step: the weak variance is at most `16 b E + v + 4 / 3 b ^ 2`. -/
private theorem sqrt_mul_add_le {κ E v b w S : ℝ} (hκ : 0 ≤ κ) (hE : 0 ≤ E) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (hbw : b ≤ w) (hS : S ≤ 8 * b * (E + E) + v + 4 / 3 * b ^ 2) :
    E + (√(2 * κ) * (√S + √v) + 2 * κ * (w + b)) ≤
      2 * E + 2 * √(2 * κ * v) + 12 * κ * w + 2 * √κ * b := by
  have h1 : √S ≤ 4 * √(b * E) + √v + 7 / 6 * b := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hS.trans ?_⟩
    have h2 := Real.sq_sqrt (mul_nonneg hb hE)
    have h3 := Real.sq_sqrt hv
    nlinarith [mul_nonneg (Real.sqrt_nonneg (b * E)) (Real.sqrt_nonneg v),
      mul_nonneg (Real.sqrt_nonneg (b * E)) hb, mul_nonneg (Real.sqrt_nonneg v) hb, sq_nonneg b]
  have h4 : √(2 * κ) * (4 * √(b * E)) ≤ E + 8 * κ * b := by
    have h5 := two_mul_le_add_sq (√E) (2 * √(2 * κ) * √b)
    simp only [mul_pow] at h5
    rw [Real.sq_sqrt hE, Real.sq_sqrt (by positivity), Real.sq_sqrt hb] at h5
    rw [Real.sqrt_mul hb]
    linarith
  have h6 : √(2 * κ) * (7 / 6 * b) ≤ 2 * √κ * b := by
    have h7 : √(2 * κ) ≤ 12 / 7 * √κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hκ]
      linarith
    linarith [mul_le_mul_of_nonneg_right h7 hb]
  have h8 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 * κ))
  have h9 := mul_le_mul_of_nonneg_left hbw hκ
  rw [Real.sqrt_mul (by positivity) v]
  linarith

variable {T ι Z : Type*} [Fintype ι] [MeasurableSpace Z] {μ : ι → Measure Z}
  [∀ i, IsProbabilityMeasure (μ i)] [Countable T] [Nonempty T] {f : ι → T → Z → ℝ} {F : ι → Z → ℝ}

omit [MeasurableSpace Z] [Countable T] in
/-- The largest absolute value of the sums as a supremum over the terms with both signs. -/
private theorem iSup_sum_labelSign_mul_eq (hfF : ∀ i t x, |f i t x| ≤ F i x) (z : ι → Z) :
    ⨆ p : T × Bool, ∑ i, labelSign p.2 * f i p.1 (z i) = ⨆ t, |∑ i, f i t (z i)| := by
  simp only [← Finset.mul_sum]
  exact iSup_labelSign_mul_eq_iSup_abs (S := fun t ↦ ∑ i, f i t (z i))
    ⟨∑ i, F i (z i), forall_mem_range.2 fun t ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hfF i t (z i))⟩

/-- The weak variance for both signs, in terms of the second moment of the largest envelope. -/
private theorem integral_iSup_sum_sq_labelSign_le (hf : ∀ i t, Measurable (f i t))
    (hF : ∀ i, MemLp (F i) 2 (μ i))
    (hfF : ∀ i t x, |f i t x| ≤ F i x) (h0 : ∀ i t, ∫ x, f i t x ∂μ i = 0) {v : ℝ}
    (hv : ∀ t, ∑ i, ∫ x, f i t x ^ 2 ∂μ i ≤ v) :
    ∫ z, (⨆ p : T × Bool, ∑ i, (labelSign p.2 * f i p.1 (z i)) ^ 2) ∂Measure.pi μ ≤
      8 * √(∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) *
        (∫ z, (⨆ t, |∑ i, f i t (z i)|) ∂Measure.pi μ +
          ∫ z, (⨆ t, |∑ i, f i t (z i)|) ∂Measure.pi μ) + v +
            4 / 3 * ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ := by
  have h := integral_iSup_sum_sq_le_of_memLp (μ := μ) (v := v)
    (f := fun (p : T × Bool) i x ↦ labelSign p.2 * f i p.1 x)
    (fun p i ↦ (hf i p.1).const_mul _) hF
    (fun i ↦ ae_of_all _ fun x p ↦ by simpa [abs_mul] using hfF i p.1 x)
    (fun p i ↦ by rw [integral_const_mul, h0, mul_zero])
    fun p ↦ by
      have h1 : labelSign p.2 ^ 2 = 1 := by rw [← sq_abs, abs_labelSign, one_pow]
      simpa only [mul_pow, h1, one_mul] using hv p.1
  have hneg (z : ι → Z) : ⨆ p : T × Bool, ∑ i, -(labelSign p.2 * f i p.1 (z i)) =
      ⨆ t, |∑ i, f i t (z i)| := by
    have h1 := iSup_sum_labelSign_mul_eq (f := fun i t x ↦ -f i t x) (F := F)
      (fun i t x ↦ by simpa using hfF i t x) z
    simpa only [mul_neg, Finset.sum_neg_distrib, abs_neg] using h1
  simpa only [hneg, iSup_sum_labelSign_mul_eq hfF] using h

omit [Fintype ι] [∀ i, IsProbabilityMeasure (μ i)] [Countable T] [Nonempty T] in
/-- The wimpy variance and the second moments for both signs, as lower integrals. -/
private theorem lintegral_sq_labelSign_mul_le (hf : ∀ i t, Measurable (f i t))
    (hF : ∀ i, MemLp (F i) 2 (μ i)) (hfF : ∀ i t x, |f i t x| ≤ F i x) (i : ι) (p : T × Bool) :
    ∫⁻ x, ENNReal.ofReal ((labelSign p.2 * f i p.1 x) ^ 2) ∂μ i =
      ENNReal.ofReal (∫ x, f i p.1 x ^ 2 ∂μ i) := by
  have h1 : labelSign p.2 ^ 2 = 1 := by rw [← sq_abs, abs_labelSign, one_pow]
  simp only [mul_pow, h1, one_mul]
  exact (ofReal_integral_eq_lintegral_ofReal ((hF i).mono' (hf i p.1).aestronglyMeasurable
    (ae_of_all _ fun x ↦ hfF i p.1 x)).integrable_sq (ae_of_all _ fun x ↦ sq_nonneg _)).symm

omit [Nonempty T] in
/-- The largest sum of squares is integrable, for both signs. -/
private theorem integrable_iSup_sum_sq_labelSign (hf : ∀ i t, Measurable (f i t))
    (hF : ∀ i, MemLp (F i) 2 (μ i)) (hfF : ∀ i t x, |f i t x| ≤ F i x) :
    Integrable (fun z : ι → Z ↦ ⨆ p : T × Bool,
      ∑ i, (labelSign p.2 * f i p.1 (z i)) ^ 2) (Measure.pi μ) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ((hF i).comp_measurePreserving
    (measurePreserving_eval μ i)).integrable_sq).mono' (Measurable.iSup fun p ↦
      Finset.measurable_fun_sum _ fun i _ ↦ (((hf i p.1).comp
        (measurable_pi_apply i)).const_mul _).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun p ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Real.iSup_le (fun p ↦ Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  refine sq_le_sq.2 (le_trans ?_ (le_abs_self _))
  simpa [abs_mul] using hfF i p.1 (z i)

/-- The upper deviation of the largest absolute value, for real numbers. -/
private theorem eLpNorm_posPart_iSup_abs_sum_sub_le (hf : ∀ i t, Measurable (f i t))
    (hFm : ∀ i, Measurable (F i)) (hF : ∀ i, MemLp (F i) 2 (μ i))
    (hfF : ∀ i t x, |f i t x| ≤ F i x) (h0 : ∀ i t, ∫ x, f i t x ∂μ i = 0) {v m q : ℝ}
    (hv : ∀ t, ∑ i, ∫ x, f i t x ^ 2 ∂μ i ≤ v) (hm : ∀ i, ∫ x, F i x ^ 2 ∂μ i ≤ m)
    (hq : 2 ≤ q) :
    eLpNorm (fun z ↦ max ((⨆ t, |∑ i, f i t (z i)|) -
        ∫ z, ⨆ t, |∑ i, f i t (z i)| ∂Measure.pi μ) 0) (ENNReal.ofReal q) (Measure.pi μ) ≤
      ENNReal.ofReal (√(2 * (1.271 * q)) *
        (√(∫ z, (⨆ p : T × Bool, ∑ i, (labelSign p.2 * f i p.1 (z i)) ^ 2) ∂Measure.pi μ) + √v)) +
      ENNReal.ofReal (2 * (1.271 * q)) *
        (eLpNorm (fun z ↦ ⨆ i, F i (z i)) (ENNReal.ofReal q) (Measure.pi μ) +
          ENNReal.ofReal √m) := by
  have hF0 (i : ι) (x : Z) : 0 ≤ F i x :=
    (abs_nonneg _).trans (hfF i (Classical.arbitrary T) x)
  have h := eLpNorm_posPart_iSup_sum_sub_integral_le_of_centered (P := μ)
    (f := fun i (p : T × Bool) x ↦ labelSign p.2 * f i p.1 x)
    (W := fun z ↦ ENNReal.ofReal (⨆ i, F i (z i))) (s := ENNReal.ofReal v)
    (m := ENNReal.ofReal m) (fun i p ↦ (hf i p.1).const_mul _)
    (fun i p ↦ by rw [integral_const_mul, h0, mul_zero])
    (fun i x ↦ ⟨F i x, forall_mem_range.2 fun p ↦ by simpa [abs_mul] using hfF i p.1 x⟩)
    (fun p ↦ by
      simp only [lintegral_sq_labelSign_mul_le hf hF hfF]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal (hv p.1))
    (fun i p ↦ by
      rw [lintegral_sq_labelSign_mul_le hf hF hfF]
      refine ENNReal.ofReal_le_ofReal ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hF i).integrable_sq (ae_of_all _ fun x ↦ ?_)).trans (hm i))
      exact sq_le_sq.2 ((hfF i p.1 x).trans (le_abs_self _)))
    (Measurable.iSup fun i ↦ (hFm i).comp (measurable_pi_apply i)).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun z i p ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_labelSign, one_mul]
      exact ENNReal.ofReal_le_ofReal ((hfF i p.1 _).trans
        (le_ciSup (f := fun i ↦ F i (z i)) (finite_range _).bddAbove i))) hq
  have hW := eLpNorm_ofReal (p := ENNReal.ofReal q) (μ := Measure.pi μ)
    (fun z : ι → Z ↦ ⨆ i, F i (z i)) (ae_of_all _ fun z ↦ Real.iSup_nonneg fun i ↦ hF0 i _)
  simp only [Function.comp_def] at hW
  simp only [iSup_sum_labelSign_mul_eq hfF, hW, mul_assoc] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_iSup_sum_sq_labelSign hf hF hfF)
    (ae_of_all _ fun z ↦ Real.iSup_nonneg fun p ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at h
  have hr (x : ℝ) : ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal √x := by
    rcases le_total 0 x with hx | hx
    · rw [ENNReal.ofReal_rpow_of_nonneg hx one_half_pos.le, Real.sqrt_eq_rpow]
    · rw [ENNReal.ofReal_of_nonpos hx, Real.sqrt_eq_zero_of_nonpos hx,
        ENNReal.zero_rpow_of_pos one_half_pos, ENNReal.ofReal_zero]
  simp only [hr] at h
  rwa [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

/-- If the largest envelope is square integrable, then each envelope is, with a second moment that
is not larger. -/
private theorem memLp_and_integral_sq_le (hFm : ∀ i, Measurable (F i)) (hF0 : ∀ i x, 0 ≤ F i x)
    (h : MemLp (fun z ↦ ⨆ i, F i (z i)) 2 (Measure.pi μ)) (i : ι) :
    MemLp (F i) 2 (μ i) ∧
      ∫ x, F i x ^ 2 ∂μ i ≤ ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ := by
  have hi : MemLp (fun z : ι → Z ↦ F i (z i)) 2 (Measure.pi μ) :=
    h.mono' ((hFm i).comp (measurable_pi_apply i)).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hF0 i _)]
      exact le_ciSup (f := fun i ↦ F i (z i)) (finite_range _).bddAbove i)
  constructor
  · have h1 := (memLp_map_measure_iff (f := Function.eval i) (hFm i).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).2 hi
    rwa [(measurePreserving_eval μ i).map_eq] at h1
  · rw [← integral_comp_eval (μ := μ) ((hFm i).pow_const 2).aestronglyMeasurable]
    refine integral_mono hi.integrable_sq ?_ fun z ↦
      le_ciSup (f := fun i ↦ F i (z i) ^ 2) (finite_range _).bddAbove i
    simpa only [Real.iSup_pow_of_ne_zero (fun i ↦ hF0 i _) two_ne_zero] using h.integrable_sq

/-- The norm of a nonnegative variable is at most its mean plus the norm of its upper deviation. -/
private theorem eLpNorm_le_posPart_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) (h0 : ∀ ω, 0 ≤ Y ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm Y p P ≤ eLpNorm (fun ω ↦ max (Y ω - ∫ ω, Y ω ∂P) 0) p P +
      ENNReal.ofReal (∫ ω, Y ω ∂P) := by
  refine (eLpNorm_mono_real (g := fun ω ↦ max (Y ω - ∫ ω, Y ω ∂P) 0 + ∫ ω, Y ω ∂P) hY
    fun ω ↦ ?_).trans ((eLpNorm_add_const_le _ _ hp).trans_eq ?_)
  · rw [Real.norm_of_nonneg (h0 ω)]
    linarith [le_max_left (Y ω - ∫ ω, Y ω ∂P) 0]
  · rw [Real.eNorm_of_nonneg (integral_nonneg h0)]

/-- **Moments of the largest absolute value of an empirical process** (Boucheron, Lugosi and
Massart, second bound of Theorem 15.14, with smaller constants). Let `x i` be independent, let
`f i t` be a countable family of centered functions with envelopes `F i`, let
`∑ i, 𝔼 f i t (x i) ^ 2 ≤ v` for all `t`, and let `M = max_i F i (x i)`. For
`Z = ⨆ t, |∑ i, f i t (x i)|`, real `q ≥ 2` and `κ = 1.271`,
`‖Z‖_q ≤ 2 𝔼 Z + 2 √(2 κ q v) + 12 κ q ‖M‖_q + 2 √(κ q) ‖M‖_2`. -/
theorem eLpNorm_iSup_abs_sum_le_of_centered (hf : ∀ i t, Measurable (f i t))
    (hFm : ∀ i, Measurable (F i)) (hfF : ∀ i t x, |f i t x| ≤ F i x)
    (h0 : ∀ i t, ∫ x, f i t x ∂μ i = 0) {v q : ℝ} (hv : ∀ t, ∑ i, ∫ x, f i t x ^ 2 ∂μ i ≤ v)
    (hq : 2 ≤ q) :
    eLpNorm (fun z ↦ ⨆ t, |∑ i, f i t (z i)|) (ENNReal.ofReal q) (Measure.pi μ) ≤
      ENNReal.ofReal (2 * ∫ z, ⨆ t, |∑ i, f i t (z i)| ∂Measure.pi μ +
        2 * √(2 * (1.271 * q) * v)) +
      ENNReal.ofReal (12 * (1.271 * q)) *
        eLpNorm (fun z ↦ ⨆ i, F i (z i)) (ENNReal.ofReal q) (Measure.pi μ) +
      ENNReal.ofReal (2 * √(1.271 * q)) *
        eLpNorm (fun z ↦ ⨆ i, F i (z i)) 2 (Measure.pi μ) := by
  set P := Measure.pi μ
  set M : (ι → Z) → ℝ := fun z ↦ ⨆ i, F i (z i) with hMdef
  set Y : (ι → Z) → ℝ := fun z ↦ ⨆ t, |∑ i, f i t (z i)| with hYdef
  have hq0 : 0 < 1.271 * q := by linarith
  have hF0 (i : ι) (x : Z) : 0 ≤ F i x :=
    (abs_nonneg _).trans (hfF i (Classical.arbitrary T) x)
  have hMm : Measurable M := .iSup fun i ↦ (hFm i).comp (measurable_pi_apply i)
  have hY0 (z : ι → Z) : 0 ≤ Y z := Real.iSup_nonneg fun t ↦ abs_nonneg _
  have hE : 0 ≤ ∫ z, Y z ∂P := integral_nonneg hY0
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _).trans
    (hv (Classical.arbitrary T))
  -- If `‖M‖_q = ∞`, there is nothing to prove.
  by_cases hMq : eLpNorm M (ENNReal.ofReal q) P = ∞
  · rw [hMq, ENNReal.mul_top (by simpa using hq0)]
    simp
  have hML : MemLp M (ENNReal.ofReal q) P := (memLp_iff_eLpNorm_of_ne_zero
    (by simpa using (by linarith : 0 < q))).2 (lt_top_iff_ne_top.2 hMq)
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hM2 : MemLp M 2 P := hML.mono_exponent h2q
  have hF (i : ι) := (memLp_and_integral_sq_le hFm hF0 hM2 i).1
  have hsq0 (z : ι → Z) : 0 ≤ ⨆ i, F i (z i) ^ 2 := Real.iSup_nonneg fun i ↦ sq_nonneg _
  have hb2 : √(∫ z, ⨆ i, F i (z i) ^ 2 ∂P) = (eLpNorm M 2 P).toReal := by
    rw [hM2.eLpNorm_two_eq_ofReal_sqrt_integral, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs, M,
      Real.iSup_pow_of_ne_zero (fun i ↦ hF0 i _) two_ne_zero]
  set b := (eLpNorm M 2 P).toReal with hbdef
  set w := (eLpNorm M (ENNReal.ofReal q) P).toReal with hwdef
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hS := integral_iSup_sum_sq_labelSign_le hf hF hfF h0 hv
  rw [hb2, ← Real.sq_sqrt (integral_nonneg hsq0), hb2] at hS
  set S := ∫ z, (⨆ p : T × Bool, ∑ i, (labelSign p.2 * f i p.1 (z i)) ^ 2) ∂P
  have hnum := sqrt_mul_add_le hq0.le hE hv0 hb0
    (ENNReal.toReal_mono hMq (eLpNorm_le_eLpNorm_of_exponent_le h2q)) hS
  have hm (i : ι) : ∫ x, F i x ^ 2 ∂μ i ≤ b ^ 2 := by
    rw [← hb2, Real.sq_sqrt (integral_nonneg hsq0)]
    exact (memLp_and_integral_sq_le hFm hF0 hM2 i).2
  have hYm : Measurable Y := .iSup fun t ↦ continuous_abs.measurable.comp
    (Finset.measurable_fun_sum _ fun i _ ↦ (hf i t).comp (measurable_pi_apply i))
  have hdev := eLpNorm_posPart_iSup_abs_sum_sub_le hf hFm hF hfF h0 hv hm hq
  have hMqb : eLpNorm M (ENNReal.ofReal q) P = ENNReal.ofReal w :=
    (ENNReal.ofReal_toReal hMq).symm
  refine (eLpNorm_le_posPart_add hYm.aestronglyMeasurable hY0 (one_le_two.trans h2q)).trans
    ((add_le_add_left hdev _).trans ?_)
  rw [hMqb, ← ENNReal.ofReal_toReal hM2.eLpNorm_ne_top, Real.sqrt_sq hb0]
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hb0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hE]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The wimpy variance is bounded by the mean and by the second moment of the largest envelope. -/
private theorem sum_integral_sq_le_sq_add (hf : ∀ i t, Measurable (f i t))
    (hFm : ∀ i, Measurable (F i)) (hfF : ∀ i t x, |f i t x| ≤ F i x)
    (h0 : ∀ i t, ∫ x, f i t x ∂μ i = 0)
    (hM : MemLp (fun z ↦ ⨆ i, F i (z i)) 2 (Measure.pi μ)) (t : T) :
    ∑ i, ∫ x, f i t x ^ 2 ∂μ i ≤
      (2 * √2 * (∫ z, ⨆ t, |∑ i, f i t (z i)| ∂Measure.pi μ) +
        √(∫ z, (⨆ i, F i (z i)) ^ 2 ∂Measure.pi μ)) ^ 2 := by
  have hF0 (i : ι) (x : Z) : 0 ≤ F i x :=
    (abs_nonneg _).trans (hfF i (Classical.arbitrary T) x)
  have hF (i : ι) := (memLp_and_integral_sq_le hFm hF0 hM i).1
  have hL (i : ι) : MemLp (f i t) 2 (μ i) :=
    (hF i).mono' (hf i t).aestronglyMeasurable (ae_of_all _ fun x ↦ hfF i t x)
  have hsup (z : ι → Z) (t : T) : |∑ i, f i t (z i)| ≤ ∑ i, F i (z i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hfF i t _)
  have hi : Integrable (fun z ↦ ⨆ t, |∑ i, f i t (z i)|) (Measure.pi μ) := by
    refine integrable_iSup_of_abs_le (fun t ↦ Measurable.aemeasurable ?_)
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_comp_eval ((hF i).integrable one_le_two))
      (ae_of_all _ fun z t ↦ by rw [abs_abs]; exact hsup z t)
    exact measurable_norm.comp
      (Finset.measurable_fun_sum _ fun i _ ↦ (hf i t).comp (measurable_pi_apply i))
  have h := (iIndepFun_pi (μ := μ) (X := fun i x ↦ f i t x)
    fun i ↦ (hf i t).aemeasurable).sqrt_sum_integral_norm_sq_le
      (fun i ↦ (hL i).comp_measurePreserving (measurePreserving_eval μ i)) fun i ↦
        (integral_comp_eval (μ := μ) (i := i) (hf i t).aestronglyMeasurable).trans (h0 i t)
  have he (i : ι) : ∫ z, ‖f i t (z i)‖ ^ 2 ∂Measure.pi μ = ∫ x, f i t x ^ 2 ∂μ i := by
    simp only [Real.norm_eq_abs, sq_abs]
    exact integral_comp_eval (μ := μ) (i := i) (f := fun x ↦ f i t x ^ 2)
      ((hf i t).pow_const 2).aestronglyMeasurable
  simp only [he] at h
  have hE : 0 ≤ ∫ z, ⨆ t, |∑ i, f i t (z i)| ∂Measure.pi μ :=
    integral_nonneg fun z ↦ Real.iSup_nonneg fun t ↦ abs_nonneg _
  refine (Real.sqrt_le_left (by positivity)).1 (h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun z ↦ norm_nonneg _) hi
      (ae_of_all _ fun z ↦ le_ciSup (f := fun t ↦ |∑ i, f i t (z i)|)
        ⟨_, forall_mem_range.2 (hsup z)⟩ t)) (by positivity))
    (Real.sqrt_le_sqrt (integral_mono_of_nonneg
      (ae_of_all _ fun z ↦ Real.iSup_nonneg fun i ↦ sq_nonneg _) hM.integrable_sq
        (ae_of_all _ fun z ↦ Real.iSup_le (fun i ↦ ?_) (sq_nonneg _))))))
  exact pow_le_pow_left₀ (norm_nonneg _) ((hfF i t _).trans
    (le_ciSup (f := fun i ↦ F i (z i)) (finite_range _).bddAbove i)) 2

/-- The numerical step for `eLpNorm_iSup_abs_sum_le_mul`. -/
private theorem sqrt_mul_sq_le {q E w : ℝ} (hq : 2 ≤ q) (hE0 : 0 ≤ E) (hw0 : 0 ≤ w) :
    2 * √(1.271 * q) ≤ 1.6 * q ∧
      2 * E + 2 * √(2 * (1.271 * q) * (2 * √2 * E + w) ^ 2) ≤ 8 * q * E + 2.4 * q * w := by
  have hr : √(1.271 * q) ≤ 0.8 * q := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hr0 := Real.sqrt_nonneg (1.271 * q)
  refine ⟨by linarith, ?_⟩
  have h2 : √2 ≤ 1.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
  have e : 2 * E + 2 * (√2 * √(1.271 * q) * (2 * √2 * E + w)) =
      2 * E + 8 * √(1.271 * q) * E + 2 * √2 * √(1.271 * q) * w := by
    linear_combination 4 * √(1.271 * q) * E * hs
  have h3 : √2 * √(1.271 * q) ≤ 1.5 * (0.8 * q) := by gcongr
  have h4 := mul_le_mul_of_nonneg_right h3 hw0
  have h5 := mul_le_mul_of_nonneg_right hr hE0
  have h6 := mul_le_mul_of_nonneg_right hq hE0
  linarith

/-- **The Hoffmann-Jørgensen inequality for moments** (Boucheron, Lugosi and Massart,
Exercise 11.18, for centered variables): with the notation of `eLpNorm_iSup_abs_sum_le_of_centered`,
`‖Z‖_q ≤ 8 q 𝔼 Z + 20 q ‖M‖_q` for real `q ≥ 2`. -/
theorem eLpNorm_iSup_abs_sum_le_mul (hf : ∀ i t, Measurable (f i t))
    (hFm : ∀ i, Measurable (F i)) (hfF : ∀ i t x, |f i t x| ≤ F i x)
    (h0 : ∀ i t, ∫ x, f i t x ∂μ i = 0) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun z ↦ ⨆ t, |∑ i, f i t (z i)|) (ENNReal.ofReal q) (Measure.pi μ) ≤
      ENNReal.ofReal (8 * q * ∫ z, ⨆ t, |∑ i, f i t (z i)| ∂Measure.pi μ) +
        ENNReal.ofReal (20 * q) *
          eLpNorm (fun z ↦ ⨆ i, F i (z i)) (ENNReal.ofReal q) (Measure.pi μ) := by
  set M : (ι → Z) → ℝ := fun z ↦ ⨆ i, F i (z i) with hMdef
  by_cases hMq : eLpNorm M (ENNReal.ofReal q) (Measure.pi μ) = ∞
  · rw [hMq, ENNReal.mul_top (by simpa using (by linarith : 0 < q))]
    simp
  have hML : MemLp M (ENNReal.ofReal q) (Measure.pi μ) := (memLp_iff_eLpNorm_of_ne_zero
    (by simpa using (by linarith : 0 < q))).2 (lt_top_iff_ne_top.2 hMq)
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hM2 : MemLp M 2 (Measure.pi μ) := hML.mono_exponent h2q
  set w := √(∫ z, M z ^ 2 ∂Measure.pi μ) with hw
  set E := ∫ z, ⨆ t, |∑ i, f i t (z i)| ∂Measure.pi μ with hE
  have hE0 : 0 ≤ E := integral_nonneg fun z ↦ Real.iSup_nonneg fun t ↦ abs_nonneg _
  have hwM : eLpNorm M 2 (Measure.pi μ) = ENNReal.ofReal w := by
    simpa only [Real.norm_eq_abs, sq_abs] using hM2.eLpNorm_two_eq_ofReal_sqrt_integral
  have h := eLpNorm_iSup_abs_sum_le_of_centered (v := (2 * √2 * E + w) ^ 2) hf hFm hfF h0
    (fun t ↦ sum_integral_sq_le_sq_add hf hFm hfF h0 hM2 t) hq
  refine h.trans ?_
  have hwq : ENNReal.ofReal w ≤ eLpNorm M (ENNReal.ofReal q) (Measure.pi μ) :=
    hwM ▸ eLpNorm_le_eLpNorm_of_exponent_le h2q
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨hr, hreal⟩ := sqrt_mul_sq_le hq hE0 hw0
  rw [hwM]
  calc _ ≤ ENNReal.ofReal (8 * q * E + 2.4 * q * w) +
        ENNReal.ofReal (12 * (1.271 * q)) * eLpNorm M (ENNReal.ofReal q) (Measure.pi μ) +
        ENNReal.ofReal (1.6 * q) * eLpNorm M (ENNReal.ofReal q) (Measure.pi μ) := by
        gcongr
    _ ≤ ENNReal.ofReal (8 * q * E) +
        ENNReal.ofReal (2.4 * q) * eLpNorm M (ENNReal.ofReal q) (Measure.pi μ) +
        ENNReal.ofReal (12 * (1.271 * q)) * eLpNorm M (ENNReal.ofReal q) (Measure.pi μ) +
        ENNReal.ofReal (1.6 * q) * eLpNorm M (ENNReal.ofReal q) (Measure.pi μ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 2.4 * q) (by positivity)]
        gcongr
    _ ≤ _ := by
        rw [add_assoc, add_assoc, ← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr
        linarith

end ProbabilityTheory
