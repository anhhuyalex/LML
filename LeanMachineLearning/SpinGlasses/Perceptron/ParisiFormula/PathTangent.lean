/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DistributionFunctionFubini
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentFamily
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentRestriction
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.MeanParisiFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightFunctionTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# The tangents of the path functionals at a monotone path

Let `p` be a monotone path with values in `[0, T]`, and let `G` be the second moment of the
derivative along the recursion for the distribution function of `p`. Let `J v = ∫ G over [0, v]`.
For a convex terminal function `f`, the value `V` of the recursion satisfies
`V(q) ≥ V(p) - ½ (∫ J (q u) du - ∫ J (p u) du)` for all paths `q`. This is the tangent of `V`,
which is a convex function of the distribution function of the path. The file also has the mean of
this inequality over a random terminal function, and the inequality for the field functional. The
total variance is arbitrary for the field functional, so `J` does not depend on it there.

For a constant path these are the inequalities of the file `ConstantPathTangent`.

## Main results

* `SpinGlasses.IsMonotonePath.sub_sum_mul_integral_le_stepPathRecursion`: the tangent of `V`.
* `SpinGlasses.IsMonotonePath.integral_sub_sum_mul_integral_le`: the mean over a random terminal
  function.
* `SpinGlasses.IsMonotonePath.sub_sum_mul_integral_le_isingFieldFunctional`: the tangent of the
  field functional.
* `SpinGlasses.parisiDerivSecondMomentOfWeight_log_cosh_eq`: the total variance has no effect on the
  second moments for `log cosh`.
-/

public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

/-- The distribution function of the law of the path `q`. -/
local notation "𝔽[" q "]" => fun s =>
  Measure.real (Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))) (Iic s)

variable {f p : ℝ → ℝ} {D D₂ T : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- The distribution function of a path is an admissible weight function. -/
theorem IsMonotonePath.weight_measureReal_Iic (hp : IsMonotonePath T p) (S : ℝ) :
    MonotoneOn 𝔽[p] (Icc 0 S) ∧ MapsTo 𝔽[p] (Icc 0 S) (Icc 0 1) := by
  have := hp.isProbabilityMeasure_map
  exact ⟨(monotone_measureReal_Iic _).monotoneOn _,
    fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩⟩

/-- **Fubini's theorem for a path:** the integral of a continuous function `G` against the
distribution function of a path `p` is `∫ G over [0, T]` minus the mean of `∫ G over [0, p u]`. -/
theorem IsMonotonePath.integral_measureReal_Iic_mul (hp : IsMonotonePath T p) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 T)) :
    ∫ t in 0..T, 𝔽[p] t * G t = (∫ t in 0..T, G t) - ∫ u in (0 : ℝ)..1, ∫ t in 0..p u, G t := by
  have := hp.isProbabilityMeasure_map
  have hT := hp.nonneg_total
  have hae := hp.ae_map_mem_Icc
  have hi {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : IntervalIntegrable G volume a b :=
    (hG.mono (ordConnected_Icc.uIcc_subset ha hb)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have h1 : T ∈ Icc 0 T := right_mem_Icc.2 hT
  have hJ : ContinuousOn (fun s => ∫ t in 0..s, G t) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hi h0 h1) left_mem_uIcc
    rwa [uIcc_of_le hT] at this
  have hJm := hJ.aestronglyMeasurable (μ := (volume.restrict (Ioo (0 : ℝ) 1)).map p)
    measurableSet_Icc
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hJm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ
  have e : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)).map p,
      ∫ t in s..T, G t = (∫ t in 0..T, G t) - ∫ t in 0..s, G t := hae.mono fun s hs =>
    (intervalIntegral.integral_interval_sub_left (hi h0 h1) (hi h0 hs)).symm
  rw [MeasureTheory.integral_measureReal_Iic_mul hT hae (hi h0 h1), integral_congr_ae e,
    integral_sub (integrable_const _) (.of_bound hJm M (hae.mono hM))]
  rw [integral_map hp.aemeasurable hJm, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo]
  simp only [integral_const, probReal_univ, one_smul]

/-- **The difference of two distribution functions** against a continuous function `G`: it is the
difference of the means of the integrals of `G` along the two paths. -/
theorem IsMonotonePath.integral_measureReal_Iic_sub_mul (hp : IsMonotonePath T p) {p' G : ℝ → ℝ}
    (hp' : IsMonotonePath T p') (hG : ContinuousOn G (Icc 0 T)) :
    ∫ t in 0..T, (𝔽[p'] t - 𝔽[p] t) * G t =
      (∫ u in (0 : ℝ)..1, ∫ t in 0..p u, G t) - ∫ u in (0 : ℝ)..1, ∫ t in 0..p' u, G t := by
  have hT := hp.nonneg_total
  have hG' : ContinuousOn G (uIcc 0 T) := by rwa [uIcc_of_le hT]
  have hi {q : ℝ → ℝ} (hq : IsMonotonePath T q) := (((hq.weight_measureReal_Iic T).1.mono
    (uIcc_of_le hT).le).intervalIntegrable (μ := volume)).mul_continuousOn hG'
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hi hp') (hi hp), hp.integral_measureReal_Iic_mul hG,
    hp'.integral_measureReal_Iic_mul hG]
  ring

/-- **The tangent of the recursion at a monotone path** `p`, for step paths `q`. Here `G` is the
second moment of the derivative for the distribution function of `p`. -/
theorem IsMonotonePath.sub_sum_mul_integral_le_stepPathRecursion (hp : IsMonotonePath T p)
    (hq : IsStepPath k ζ q) (hqT : q k ≤ T) (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hconv : ConvexOn ℝ univ f) :
    monotonePathRecursion f T p - (∑ i ∈ Finset.range k, (ζ (i + 1) - ζ i) *
        (∫ t in 0..q (i + 1), parisiDerivSecondMomentOfWeight f T 𝔽[p] t) -
      ∫ u in (0 : ℝ)..1, ∫ t in 0..p u, parisiDerivSecondMomentOfWeight f T 𝔽[p] t) / 2 ≤
        stepPathRecursion f T k ζ q := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hw := hp.weight_measureReal_Iic T
  have hq' := hq.isMonotonePath hqT
  have hG := continuousOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2
  have h := hp.integral_measureReal_Iic_sub_mul_le hq' hf hD hf' hD₂ hconv
  rw [hp.integral_measureReal_Iic_sub_mul hq' hG] at h
  rw [monotonePathRecursion_stepPath hL.continuous.measurable hL.isBigO_one_add_abs hq hqT,
    hq.integral_comp_eq_sum fun s =>
        ∫ t in 0..s, parisiDerivSecondMomentOfWeight f T 𝔽[p] t] at h
  linarith

/-! ### The mean over a random terminal function -/

section Family

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ} (hm : Measurable (Function.uncurry f)) (hf : ∀ θ, Differentiable ℝ (f θ))
  (hD : ∀ θ x, |deriv (f θ) x| ≤ D) (hf' : ∀ θ, Differentiable ℝ (deriv (f θ)))
  (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂)
include hm hf hD hf' hD₂

/-- The integral of the second moments over `[0, v]` is an integrable function of the terminal
function. -/
theorem IsMonotonePath.integrable_integral_secondMoment (hp : IsMonotonePath T p) {v : ℝ}
    (hv : v ∈ Icc 0 T) : Integrable
      (fun θ => ∫ t in 0..v, parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) ν := by
  have hw := hp.weight_measureReal_Iic T
  obtain ⟨J, hJ, hJe⟩ := exists_measurable_eq_integral_parisiDerivSecondMomentOfWeight hm hf hD hf'
    hD₂ hw.1 hw.2
  simp only [← hJe _ v hv]
  refine .of_bound (hJ.comp measurable_prodMk_right).aestronglyMeasurable (D ^ 2 * |v - 0|)
    (ae_of_all _ fun θ => ?_)
  rw [hJe θ v hv]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le hv.1] at ht
  have h := parisiDerivSecondMomentOfWeight_mem_Icc (hf θ) (hD θ) (hf' θ) (hD₂ θ) hw.1 hw.2
    ⟨ht.1.le, ht.2.trans hv.2⟩
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- The mean of the integrals along a path `p'` is an integrable function of the terminal function.
The second moments are the ones at the path `p`. -/
theorem IsMonotonePath.integrable_integral_integral_secondMoment (hp : IsMonotonePath T p)
    {p' : ℝ → ℝ} (hp' : IsMonotonePath T p') :
    Integrable (fun θ => ∫ u in (0 : ℝ)..1, ∫ t in 0..p' u,
      parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) ν := by
  have hw := hp.weight_measureReal_Iic T
  obtain ⟨J, hJ, hJe⟩ := exists_measurable_eq_integral_parisiDerivSecondMomentOfWeight hm hf hD hf'
    hD₂ hw.1 hw.2
  have e (θ : Θ) : ∫ u in (0 : ℝ)..1, ∫ t in 0..p' u,
      parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t =
        ∫ u in Ioo (0 : ℝ) 1, J (θ, hp'.aemeasurable.mk p' u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hp'.aemeasurable.ae_eq_mk] with u hu hu'
    rw [← hu', hJe θ _ (hp'.mem_Icc u hu)]
  simp only [e]
  refine Integrable.integral_prod_left (f := fun z => J (z.1, hp'.aemeasurable.mk p' z.2))
    (.of_bound (C := D ^ 2 * T) (hJ.comp (measurable_fst.prodMk
      (hp'.aemeasurable.measurable_mk.comp measurable_snd))).aestronglyMeasurable ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem measurableSet_Ioo).and
    hp'.aemeasurable.ae_eq_mk)] with z hz
  have hv := hp'.mem_Icc _ hz.1
  rw [← hz.2, hJe z.1 _ hv]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D ^ 2) fun t ht => ?_).trans ?_
  · rw [uIoc_of_le hv.1] at ht
    have h := parisiDerivSecondMomentOfWeight_mem_Icc (hf z.1) (hD z.1) (hf' z.1) (hD₂ z.1) hw.1
      hw.2 ⟨ht.1.le, ht.2.trans hv.2⟩
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · rw [sub_zero, abs_of_nonneg hv.1]
    exact mul_le_mul_of_nonneg_left hv.2 (sq_nonneg D)

omit hf' hD₂ in
/-- The value at a monotone path is an integrable function of the terminal function. -/
theorem IsMonotonePath.integrable_monotonePathRecursion (hp : IsMonotonePath T p)
    (h0 : Integrable (fun θ => f θ 0) ν) :
    Integrable (fun θ => monotonePathRecursion (f θ) T p) ν := by
  have hL (θ : Θ) := (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)
  obtain ⟨B, hB⟩ := exists_forall_abs_monotonePathRecursion_le D.toNNReal T
  exact (h0.abs.add (integrable_const B)).mono' (aestronglyMeasurable_monotonePathRecursion_left hm
    (ae_of_all _ fun θ => (hL θ).isBigO_one_add_abs) hp) (ae_of_all _ fun θ => hB (hL θ) hp)

/-- **The tangent of the mean value at a monotone path** `p`, for a random convex terminal function
and step paths `q`. -/
theorem IsMonotonePath.integral_sub_sum_mul_integral_le (hp : IsMonotonePath T p)
    (hq : IsStepPath k ζ q) (hqT : q k ≤ T) (h0 : Integrable (fun θ => f θ 0) ν)
    (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) :
    ∫ θ, monotonePathRecursion (f θ) T p ∂ν - (∑ i ∈ Finset.range k, (ζ (i + 1) - ζ i) *
        (∫ θ, (∫ t in 0..q (i + 1), parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) ∂ν) -
      ∫ θ, (∫ u in (0 : ℝ)..1, ∫ t in 0..p u,
        parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) ∂ν) / 2 ≤
          ∫ θ, stepPathRecursion (f θ) T k ζ q ∂ν := by
  have hL (θ : Θ) := (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)
  have hi1 := hp.integrable_monotonePathRecursion (ν := ν) hm hf hD h0
  have hi2 := (hq.isMonotonePath hqT).integrable_monotonePathRecursion (ν := ν) hm hf hD h0
  simp only [monotonePathRecursion_stepPath (hL _).continuous.measurable (hL _).isBigO_one_add_abs
    hq hqT] at hi2
  have hi3 := hp.integrable_integral_integral_secondMoment (ν := ν) hm hf hD hf' hD₂ hp
  have hi4 (i : ℕ) (hi : i ∈ Finset.range k) :=
    (hp.integrable_integral_secondMoment (ν := ν) hm hf hD hf' hD₂ (v := q (i + 1))
      ⟨hq.value_nonneg (Finset.mem_range.1 hi), (hq.value_le_last (Finset.mem_range.1 hi)).trans
        hqT⟩).const_mul (ζ (i + 1) - ζ i)
  have h := integral_mono (hi1.sub (((integrable_finsetSum _ hi4).sub hi3).div_const 2)) hi2
    fun θ => hp.sub_sum_mul_integral_le_stepPathRecursion hq hqT (hf θ) (hD θ) (hf' θ) (hD₂ θ)
      (hconv θ)
  refine le_of_eq_of_le ?_ h
  rw [integral_sub' hi1 (((integrable_finsetSum _ hi4).sub hi3).div_const 2)]
  simp only [Pi.sub_apply]
  rw [integral_div, integral_sub (integrable_finsetSum _ hi4) hi3, integral_finsetSum _ hi4]
  simp only [integral_const_mul]

end Family

/-! ### The field functional -/

/-- **The total variance has no effect on the second moments for** `log cosh`, if the weight is `1`
from the smaller total variance on. -/
theorem parisiDerivSecondMomentOfWeight_log_cosh_eq {S t : ℝ} {w : ℝ → ℝ} (hT : 0 < T) (hTS : T ≤ S)
    (hw : MonotoneOn w (Icc 0 S)) (hw01 : MapsTo w (Icc 0 S) (Icc 0 1))
    (hw1 : ∀ s ∈ Icc T S, w s = 1) (ht : t ∈ Icc 0 T) :
    parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) S w t =
      parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T w t := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have hL := Real.lipschitzWith_log_cosh
  rw [parisiDerivSecondMomentOfWeight_eq_of_smoothing h1 h2 h3 h4 hT hTS hw hw01 hw1 ht,
    ← parisiDerivSecondMomentOfWeight_add_const hL.continuous.measurable hL.isBigO_one_add_abs
      ((S - T) / 2)]
  congr 1 with x
  have := log_integral_exp_log_cosh_add_const_gaussianReal x √(S - T) 0
  simpa only [add_zero, Real.sq_sqrt (sub_nonneg.2 hTS)] using this

/-- The distribution function of a path with values in `[0, T]` is `1` from `T` on. -/
theorem IsMonotonePath.measureReal_Iic_eq_one (hp : IsMonotonePath T p) {s : ℝ} (hs : T ≤ s) :
    𝔽[p] s = 1 := by
  have := hp.isProbabilityMeasure_map
  beta_reduce
  rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1
    (hp.ae_map_mem_Icc.mono fun _ hx => hx.2.trans hs), ENNReal.toReal_one]

/-- **The tangent of the field functional at a monotone path** `h`, for step paths `q`. -/
theorem IsMonotonePath.sub_sum_mul_integral_le_isingFieldFunctional (hp : IsMonotonePath T p)
    (hq : IsStepPath k ζ q) (hqT : q k ≤ T) :
    monotoneFieldFunctional p - (∑ i ∈ Finset.range k, (ζ (i + 1) - ζ i) * (∫ t in 0..q (i + 1),
        parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T 𝔽[p] t) -
      ∫ u in (0 : ℝ)..1, ∫ t in 0..p u,
        parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T 𝔽[p] t) / 2 ≤
          isingFieldFunctional k ζ q := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (T / 2)
  have hconv : ConvexOn ℝ univ fun x => Real.log (Real.cosh x) - T / 2 := by
    simp only [sub_eq_add_neg]
    exact Real.convexOn_log_cosh.add_const _
  have hL := Real.lipschitzWith_log_cosh
  have h := hp.sub_sum_mul_integral_le_stepPathRecursion hq hqT h1 h2 h3 h4 hconv
  simp only [sub_eq_add_neg _ (T / 2), parisiDerivSecondMomentOfWeight_add_const
    hL.continuous.measurable hL.isBigO_one_add_abs] at h
  simpa only [← sub_eq_add_neg, ← isingFieldFunctional_eq_stepPathRecursion hq hqT,
    ← monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hp.mem_Icc u hu).2] using h

end SpinGlasses
