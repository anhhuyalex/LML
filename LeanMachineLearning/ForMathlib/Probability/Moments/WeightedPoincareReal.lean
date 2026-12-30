/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# A weighted Poincaré inequality for every law on the real line

Let `μ` be a probability measure on `ℝ` with a finite first moment and mean `m`, and let
`κ s = ∫ x in [s, ∞), (x - m) ∂μ`. Then
`Var f ≤ ∫ s, f' s ^ 2 * κ s`
for every absolutely continuous function `f`, where the integral is for the Lebesgue measure. If `μ`
has a density `p`, then `κ / p` is the Stein kernel of `μ`, and the inequality reads
`Var f(X) ≤ 𝔼 (τ(X) f'(X) ^ 2)`. For the standard Gaussian law `κ = p`, and this is the Gaussian
Poincaré inequality. There is equality for `f x = x`.

For two independent points `X, Y` with law `μ` we have
`(f X - f Y) ^ 2 ≤ |X - Y| ∫ f' ^ 2` over the interval between the points. The expectation of the
left-hand side is `2 Var f`, and Tonelli's theorem gives the weight on the right-hand side.

## Main results

* `ProbabilityTheory.evariance_le_lintegral_sq_mul_tail`: the inequality.
* `ProbabilityTheory.evariance_le_setLIntegral_deriv_sq_mul`: the version for differentiable
  functions on an interval, with any continuous weight that bounds the tail integral.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.9(a), for the
  special case of the exponential law.
-/

public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace ProbabilityTheory

/-- The mass between two points, as a function of the point in the middle. -/
private lemma eNorm_sub_mul_indicator_uIoc (x y s : ℝ) :
    ‖x - y‖ₑ * (Ι y x).indicator 1 s =
      ENNReal.ofReal ((Ici s).indicator 1 x * (Iio s).indicator 1 y * (x - y)) +
        ENNReal.ofReal ((Ici s).indicator 1 y * (Iio s).indicator 1 x * (y - x)) := by
  rcases le_total y x with h | h
  · by_cases h1 : s ≤ x <;> by_cases h2 : y < s <;>
      simp [uIoc_of_le h, indicator_apply, h1, h2, Real.eNorm_of_nonneg (sub_nonneg.2 h)]
    grind
  · by_cases h1 : s ≤ y <;> by_cases h2 : x < s <;>
      simp [uIoc_of_ge h, indicator_apply, h1, h2, eNorm_sub_rev x y,
        Real.eNorm_of_nonneg (sub_nonneg.2 h)]
    grind

/-- The squared increment is bounded by the integral of the squared derivative over the interval
between the points, times the length of the interval. -/
private lemma eNorm_sq_le_lintegral_of_eq_integral {f g : ℝ → ℝ} {x y : ℝ}
    (h : f x - f y = ∫ s in y..x, g s) :
    ‖f x - f y‖ₑ ^ 2 ≤ ∫⁻ s, ‖g s‖ₑ ^ 2 *
      (ENNReal.ofReal ((Ici s).indicator 1 x * (Iio s).indicator 1 y * (x - y)) +
        ENNReal.ofReal ((Ici s).indicator 1 y * (Iio s).indicator 1 x * (y - x))) := by
  have h1 : ‖f x - f y‖ₑ ≤ ∫⁻ s in Ι y x, ‖g s‖ₑ := by
    rw [h, ← eNorm_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc,
      eNorm_norm]
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 := sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset
    (μ := volume.restrict (Ι y x)) (N := univ) (f := fun s => ‖g s‖ₑ) (K := ‖x - y‖ₑ)
    (.of_forall fun _ _ => mem_univ _) (by simp [Real.eNorm_eq_ofReal_abs])
  refine ((pow_le_pow_left h1 2).trans h2).trans_eq ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top, ← lintegral_indicator measurableSet_uIoc]
  refine lintegral_congr fun s => ?_
  rw [← eNorm_sub_mul_indicator_uIoc]
  by_cases hs : s ∈ Ι y x <;> simp [hs, mul_comm]

private lemma measurable_ofReal_mul_sub :
    Measurable fun z : ℝ × ℝ × ℝ => ENNReal.ofReal
      ((Ici z.1).indicator 1 z.2.1 * (Iio z.1).indicator 1 z.2.2 * (z.2.1 - z.2.2)) := by
  have h1 : Measurable fun z : ℝ × ℝ × ℝ => (Ici z.1).indicator (1 : ℝ → ℝ) z.2.1 := by
    have h : (fun z : ℝ × ℝ × ℝ => (Ici z.1).indicator (1 : ℝ → ℝ) z.2.1) =
        {z | z.1 ≤ z.2.1}.indicator 1 := by ext z; simp [indicator_apply]
    exact h ▸ measurable_one.indicator (measurableSet_le measurable_fst measurable_snd.fst)
  have h2 : Measurable fun z : ℝ × ℝ × ℝ => (Iio z.1).indicator (1 : ℝ → ℝ) z.2.2 := by
    have h : (fun z : ℝ × ℝ × ℝ => (Iio z.1).indicator (1 : ℝ → ℝ) z.2.2) =
        {z | z.2.2 < z.1}.indicator 1 := by ext z; simp [indicator_apply]
    exact h ▸ measurable_one.indicator (measurableSet_lt measurable_snd.snd measurable_fst)
  exact ((h1.mul h2).mul (measurable_snd.fst.sub measurable_snd.snd)).ennreal_ofReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private lemma lintegral_ofReal_split (hid : Integrable id μ) (s : ℝ) :
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((Ici s).indicator 1 x * (Iio s).indicator 1 y * (x - y)) ∂μ ∂μ =
      ENNReal.ofReal (∫ x in Ici s, (x - ∫ y, y ∂μ) ∂μ) := by
  have hid' : Integrable (fun x : ℝ => x) μ := hid
  have h1 : Integrable ((Ici s).indicator fun x : ℝ => x) μ := hid'.indicator measurableSet_Ici
  have h2 : Integrable ((Iio s).indicator fun x : ℝ => x) μ := hid'.indicator measurableSet_Iio
  have h3 : Integrable ((Ici s).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have h4 : Integrable ((Iio s).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  set G : ℝ × ℝ → ℝ := fun z => (Iio s).indicator 1 z.1 * (Ici s).indicator (fun x => x) z.2 -
    (Iio s).indicator (fun x => x) z.1 * (Ici s).indicator 1 z.2
  have hG (x y : ℝ) : (Ici s).indicator 1 x * (Iio s).indicator 1 y * (x - y) = G (y, x) := by
    by_cases hx : s ≤ x <;> by_cases hy : y < s <;> simp [G, indicator_apply, hx, hy]
  have hG0 (z : ℝ × ℝ) : 0 ≤ G z := by
    by_cases hx : s ≤ z.2 <;> by_cases hy : z.1 < s <;> simp [G, indicator_apply, hx, hy]
    linarith
  have hGi : Integrable G (μ.prod μ) := (h4.mul_prod h1).sub (h2.mul_prod h3)
  have hGint : ∫ z, G z ∂μ.prod μ =
      (∫ y, (Iio s).indicator 1 y ∂μ) * (∫ x, (Ici s).indicator (fun x => x) x ∂μ) -
        (∫ y, (Iio s).indicator (fun x => x) y ∂μ) * ∫ x, (Ici s).indicator 1 x ∂μ := by
    rw [integral_sub (h4.mul_prod h1) (h2.mul_prod h3), integral_prod_mul, integral_prod_mul]
  simp only [hG]
  rw [← lintegral_prod (fun z => ENNReal.ofReal (G z)) hGi.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hGi (.of_forall hG0), hGint,
    integral_sub hid'.integrableOn (integrable_const _)]
  have hsum : ∫ y, y ∂μ = (∫ y in Ici s, y ∂μ) + ∫ y in Iio s, y ∂μ := by
    rw [← compl_Ici, integral_add_compl measurableSet_Ici hid']
  have hmass : μ.real (Iio s) = 1 - μ.real (Ici s) := by
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
  simp only [integral_indicator_one measurableSet_Ici, integral_indicator_one measurableSet_Iio,
    integral_indicator measurableSet_Ici, integral_indicator measurableSet_Iio, hmass,
    setIntegral_const, smul_eq_mul, hsum]
  congr 1
  ring

/-- **A weighted Poincaré inequality for every law on the real line.** Let `μ` be a probability
measure on `ℝ` with a finite first moment, and let `f x - f y = ∫ s in y..x, g s` for all points of
a set of full measure. Then the variance of `f` is at most the integral of `g s ^ 2` for the weight
`∫ x in [s, ∞), (x - m) ∂μ`, where `m` is the mean of `μ`. -/
theorem evariance_le_lintegral_sq_mul_tail (hid : Integrable id μ) {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Measurable g) {I : Set ℝ} (hI : ∀ᵐ x ∂μ, x ∈ I)
    (hfg : ∀ x ∈ I, ∀ y ∈ I, f x - f y = ∫ s in y..x, g s) :
    evariance f μ ≤ ∫⁻ s, ‖g s‖ₑ ^ 2 * ENNReal.ofReal (∫ x in Ici s, (x - ∫ y, y ∂μ) ∂μ) := by
  set A : ℝ → ℝ → ℝ → ℝ≥0∞ := fun s x y =>
    ENNReal.ofReal ((Ici s).indicator 1 x * (Iio s).indicator 1 y * (x - y))
  have hpt : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ‖f x - f y‖ₑ ^ 2 ≤ ∫⁻ s, ‖g s‖ₑ ^ 2 * (A s x y + A s y x) := by
    filter_upwards [hI] with y hy
    filter_upwards [hI] with x hx using eNorm_sq_le_lintegral_of_eq_integral (hfg x hx y hy)
  have hA : Measurable fun z : ℝ × ℝ × ℝ => A z.1 z.2.1 z.2.2 := measurable_ofReal_mul_sub
  have hK (s : ℝ) : ∫⁻ y, ∫⁻ x, (A s x y + A s y x) ∂μ ∂μ =
      2 * ENNReal.ofReal (∫ x in Ici s, (x - ∫ y, y ∂μ) ∂μ) := by
    have hm : Measurable fun z : ℝ × ℝ => A s z.2 z.1 :=
      hA.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
    have hswap : ∫⁻ y, ∫⁻ x, A s y x ∂μ ∂μ = ∫⁻ y, ∫⁻ x, A s x y ∂μ ∂μ :=
      lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    have hadd (y : ℝ) : ∫⁻ x, (A s x y + A s y x) ∂μ =
        ∫⁻ x, A s x y ∂μ + ∫⁻ x, A s y x ∂μ :=
      lintegral_add_left (hm.comp (measurable_const.prodMk measurable_id)) _
    simp only [hadd]
    rw [lintegral_add_left hm.lintegral_prod_right', hswap, ← two_mul,
      lintegral_ofReal_split hid]
  have h2 : 2 * evariance f μ ≤
      2 * ∫⁻ s, ‖g s‖ₑ ^ 2 * ENNReal.ofReal (∫ x in Ici s, (x - ∫ y, y ∂μ) ∂μ) := by
    have hsq (x y : ℝ) : ENNReal.ofReal ((f y - f x) ^ 2) = ‖f x - f y‖ₑ ^ 2 := by
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs, eNorm_sub_rev]
    have hm : AEMeasurable (fun z : ℝ × ℝ => ENNReal.ofReal ((f z.1 - f z.2) ^ 2)) (μ.prod μ) :=
      ((hf.aemeasurable.comp_fst.sub hf.aemeasurable.comp_snd).pow_const 2).ennreal_ofReal
    rw [← lintegral_prod_sq_sub_eq_two_mul_evariance hf.aemeasurable, lintegral_prod _ hm]
    simp only [hsq]
    refine (lintegral_mono_ae (hpt.mono fun y hy => lintegral_mono_ae hy)).trans_eq ?_
    have hF : Measurable fun z : ℝ × ℝ × ℝ =>
        ‖g z.1‖ₑ ^ 2 * (A z.1 z.2.1 z.2.2 + A z.1 z.2.2 z.2.1) :=
      ((hg.comp measurable_fst).eNorm.pow_const 2).mul (hA.add (hA.comp
        (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))))
    calc _ = ∫⁻ y, (∫⁻ s, ∫⁻ x, ‖g s‖ₑ ^ 2 * (A s x y + A s y x) ∂μ) ∂μ :=
          lintegral_congr fun y => lintegral_lintegral_swap (hF.comp
            (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).aemeasurable
      _ = ∫⁻ s, ∫⁻ y, ∫⁻ x, ‖g s‖ₑ ^ 2 * (A s x y + A s y x) ∂μ ∂μ := by
          refine lintegral_lintegral_swap (Measurable.lintegral_prod_right'
            (f := fun z : (ℝ × ℝ) × ℝ => ‖g z.1.2‖ₑ ^ 2 * (A z.1.2 z.2 z.1.1 + A z.1.2 z.1.1 z.2))
            (hF.comp (measurable_fst.snd.prodMk
              (measurable_snd.prodMk measurable_fst.fst)))).aemeasurable
      _ = _ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
          refine lintegral_congr fun s => ?_
          have hne : ‖g s‖ₑ ^ 2 ≠ ∞ := ENNReal.pow_ne_top eNorm_ne_top
          simp_rw [lintegral_const_mul' _ _ hne]
          rw [hK, mul_left_comm]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- **The weighted Poincaré inequality on an interval.** Let the law `μ` live on an interval `I`,
and let `w` be a positive continuous function on `I` which bounds the tail integral
`∫ x in [s, ∞), (x - m) ∂μ`. Then `Var f ≤ ∫ s in I, f' s ^ 2 * w s` for every function `f` that is
differentiable on `I`. Nothing is assumed about the integrability of `f` or of `f'`: if the
right-hand side is finite, then `f'` is integrable on compact subintervals. -/
theorem evariance_le_setLIntegral_deriv_sq_mul (hid : Integrable id μ) {f w : ℝ → ℝ} {I : Set ℝ}
    (hIc : I.OrdConnected) (hI : ∀ᵐ x ∂μ, x ∈ I) (hf : ∀ x ∈ I, DifferentiableAt ℝ f x)
    (hwc : ContinuousOn w I) (hw0 : ∀ x ∈ I, 0 < w x)
    (hw : ∀ s ∈ I, ∫ x in Ici s, (x - ∫ y, y ∂μ) ∂μ ≤ w s) :
    evariance f μ ≤ ∫⁻ s in I, ‖deriv f s‖ₑ ^ 2 * ENNReal.ofReal (w s) := by
  have hIm : MeasurableSet I := hIc.measurableSet
  by_cases htop : ∫⁻ s in I, ‖deriv f s‖ₑ ^ 2 * ENNReal.ofReal (w s) = ∞
  · exact htop ▸ le_top
  have hfm : AEStronglyMeasurable f μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hI]
    exact ContinuousOn.aestronglyMeasurable
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hIm
  have hfg : ∀ x ∈ I, ∀ y ∈ I, f x - f y = ∫ s in y..x, I.indicator (deriv f) s := by
    intro x hx y hy
    have hsub : uIcc y x ⊆ I := hIc.uIcc_subset hy hx
    obtain ⟨z, hz, hzmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc (hwc.mono hsub)
    have hc : ENNReal.ofReal (w z) ≠ 0 := (ENNReal.ofReal_pos.2 (hw0 z (hsub hz))).ne'
    have hsq : ENNReal.ofReal (w z) * ∫⁻ s in Ι y x, ‖deriv f s‖ₑ ^ 2 < ∞ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 htop)
      refine (setLIntegral_mono' measurableSet_uIoc fun s hs => ?_).trans
        (lintegral_mono_set (uIoc_subset_uIcc.trans hsub))
      rw [mul_comm]
      gcongr
      exact hzmin (uIoc_subset_uIcc hs)
    have hL : MemLp (deriv f) 2 (volume.restrict (Ι y x)) :=
      (AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top
        (measurable_deriv f).aestronglyMeasurable).2 (ENNReal.lt_top_of_mul_ne_top_right hsq.ne hc)
    have : IsFiniteMeasure (volume.restrict (Ι y x)) := ⟨by simp [uIoc]⟩
    have hint : IntervalIntegrable (deriv f) volume y x :=
      intervalIntegrable_iff.2 (hL.integrable one_le_two)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (hf s (hsub hs)).hasDerivAt) hint]
    exact intervalIntegral.integral_congr fun s hs => (indicator_of_mem (hsub hs) _).symm
  refine (evariance_le_lintegral_sq_mul_tail hid hfm ((measurable_deriv f).indicator hIm) hI
    hfg).trans ?_
  rw [← lintegral_indicator hIm]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ I
  · simp only [indicator_of_mem hs]
    gcongr
    exact hw s hs
  · simp [hs]

end ProbabilityTheory
