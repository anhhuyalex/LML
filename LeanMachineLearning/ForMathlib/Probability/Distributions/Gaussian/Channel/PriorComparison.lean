/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SquareDiv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelMutualInfo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import TauCeti.MeasureTheory.Function.L2Space

/-!
# The free entropy of a Gaussian channel as a function of the prior

Let `X` and `X'` be two square-integrable signals on one probability space. The free entropies of
the Gaussian channels with the inputs `X` and `X'` at the signal-to-noise ratio `lam` satisfy
`F(X) - F(X') ≤ lam √(E‖X‖²) √(E‖X - X'‖²)`. The signals do not have to be bounded, and the
dimension does not enter.

The proof has three steps. By Gibbs' inequality `F(X')` is at least the mean of `log Z` at the
observation of `X'`, where `Z` is the partition function for the law of `X`. The function `log Z` is
convex, and its gradient is `lam` times the posterior mean. So the difference is at most
`lam E⟪⟨x⟩, X - X'⟫`, where `⟨x⟩` is the posterior mean of `X`. By Jensen's inequality the posterior
mean has at most the second moment of `X`.

## Main results

* `ProbabilityTheory.integrable_and_integral_norm_sq_integral_tilted_le`: the second moment of the
  posterior mean.
* `ProbabilityTheory.log_gaussianChannelZ_sub_le`: the tangents of `log Z`.
* `ProbabilityTheory.gaussianChannelFreeEntropy_map_sub_le`: the comparison of two priors.
* `ProbabilityTheory.separableFreeEntropy_sub_le`,
  `ProbabilityTheory.abs_separableFreeEntropy_sub_le`: the comparison of two families of features
  of a separable channel.
* `ProbabilityTheory.scalarChannelFreeEntropy_map_eq`: a scalar channel is a separable channel with
  one feature; `ProbabilityTheory.abs_scalarChannelFreeEntropy_map_sub_le`: the comparison.

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473, Theorem 1, for the application to priors with finite second moments.
-/

public section

open MeasureTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The likelihood `exp (Δ⁻¹ ⟪x, y⟫ - Δ⁻¹ ‖x‖² / 2)` of a signal `x`, as a function of the
observation `y`, is integrable with mean one under the law `N(0, Δ I)` of the noise. -/
theorem integrable_and_integral_exp_inner_sub [DecidableEq ι] {Δ : ℝ} (hΔ : 0 < Δ)
    (x : EuclideanSpace ℝ ι) :
    Integrable (fun y => exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2))
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) ∧
      ∫ y, exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2)
        ∂multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)) = 1 := by
  have h : gaussianChannelZ (Measure.dirac x) Δ⁻¹ =
      fun y => exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2) :=
    funext fun y => by rw [gaussianChannelZ_def, integral_dirac]
  simpa only [h] using integrable_gaussianChannelZ_and_integral_eq_one (Measure.dirac x) hΔ

/-- The posterior mean of the Gaussian channel at the observation `y` is the mean of `x` with the
weight `exp (lam ⟪x, y⟫ - lam ‖x‖² / 2)`, divided by the partition function. -/
theorem integral_tilted_inner_sub_eq (μ : Measure (EuclideanSpace ℝ ι)) (lam : ℝ)
    (y : EuclideanSpace ℝ ι) :
    ∫ x, x ∂μ.tilted (fun x => lam * ⟪x, y⟫ - lam * ‖x‖ ^ 2 / 2) =
      (gaussianChannelZ μ lam y)⁻¹ • ∫ x, exp (lam * ⟪x, y⟫ - lam * ‖x‖ ^ 2 / 2) • x ∂μ := by
  rw [integral_tilted, ← integral_smul, gaussianChannelZ_def]
  exact integral_congr_ae (ae_of_all _ fun x => by
    beta_reduce
    rw [smul_smul, div_eq_inv_mul])

/-- The posterior mean is a strongly measurable function of the observation. -/
theorem stronglyMeasurable_integral_tilted_inner_sub (μ : Measure (EuclideanSpace ℝ ι))
    [SFinite μ] {Δ : ℝ} (hΔ : 0 < Δ) :
    StronglyMeasurable fun y : EuclideanSpace ℝ ι =>
      ∫ x, x ∂μ.tilted (fun x => Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2) := by
  simp only [integral_tilted_inner_sub_eq]
  refine (measurable_gaussianChannelZ μ hΔ).inv.stronglyMeasurable.smul
    (StronglyMeasurable.integral_prod_right (f := fun y x : EuclideanSpace ℝ ι =>
      exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2) • x) ?_)
  exact Continuous.stronglyMeasurable (by fun_prop)

/-- **The posterior mean has at most the second moment of the signal.** The prior `μ` is
square-integrable, and the observation has the law `μ ∗ N(0, Δ I)`. -/
theorem integrable_and_integral_norm_sq_integral_tilted_le [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : MemLp id 2 μ) :
    Integrable (fun y =>
        ‖∫ x, x ∂μ.tilted (fun x => Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2)‖ ^ 2)
        (μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) ∧
      ∫ y, ‖∫ x, x ∂μ.tilted (fun x => Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2)‖ ^ 2
        ∂(μ ∗ multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))) ≤ ∫ x, ‖x‖ ^ 2 ∂μ := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ))
  let L (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
    exp (Δ⁻¹ * ⟪p.2, p.1⟫ - Δ⁻¹ * ‖p.2‖ ^ 2 / 2)
  have hL (p) : 0 < L p := exp_pos _
  have hLc : Continuous L := by fun_prop
  have hone (x : EuclideanSpace ℝ ι) := integrable_and_integral_exp_inner_sub hΔ x
  have hLi : Integrable L (γ.prod μ) := by
    refine (integrable_prod_iff' hLc.aestronglyMeasurable).2 ⟨ae_of_all _ fun x => (hone x).1, ?_⟩
    refine (integrable_const (1 : ℝ)).congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (hL _).le]
    exact (hone x).2.symm
  have hsq (p) : ‖L p • p.2‖ ^ 2 / L p = L p * ‖p.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (hL p).le]
    field_simp [(hL p).ne']
  have hin (x : EuclideanSpace ℝ ι) : ∫ y, L (y, x) * ‖x‖ ^ 2 ∂γ = ‖x‖ ^ 2 := by
    rw [integral_mul_const]
    exact (congrArg (· * ‖x‖ ^ 2) (hone x).2).trans (one_mul _)
  have hqi : Integrable (fun p => L p * ‖p.2‖ ^ 2) (γ.prod μ) := by
    refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by fun_prop))).2
      ⟨ae_of_all _ fun x => (hone x).1.mul_const (‖x‖ ^ 2), ?_⟩
    refine (hμ.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (mul_nonneg (hL _).le (sq_nonneg _))]
    exact (hin x).symm
  have hu : AEStronglyMeasurable (fun p => L p • p.2) (γ.prod μ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hi' : Integrable (fun p => ‖L p • p.2‖ ^ 2 / L p) (γ.prod μ) := by simpa only [hsq] using hqi
  have h1 := integrable_norm_sq_integral_div_integral (ae_of_all _ hL) hLi hu hi'
  have h2 := integral_norm_sq_integral_div_integral_le (ae_of_all _ hL) hLi hu hi'
  simp only [hsq] at h2
  rw [integral_prod_symm _ hqi] at h2
  simp only [hin] at h2
  have hZ := gaussianChannelZ_pos μ hΔ
  have hm := measurable_gaussianChannelZ μ hΔ
  have he (y : EuclideanSpace ℝ ι) : (gaussianChannelZ μ Δ⁻¹ y) *
      ‖∫ x, x ∂μ.tilted (fun x => Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2)‖ ^ 2 =
      ‖∫ x, L (y, x) • x ∂μ‖ ^ 2 / ∫ x, L (y, x) ∂μ := by
    rw [integral_tilted_inner_sub_eq, norm_smul, norm_inv, Real.norm_of_nonneg (hZ y).le]
    change _ = ‖∫ x, exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2) • x ∂μ‖ ^ 2 / gaussianChannelZ μ Δ⁻¹ y
    generalize ‖∫ x, exp (Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2) • x ∂μ‖ = c
    field_simp [(hZ y).ne']
  rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ μ hΔ,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (by simp),
    integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hZ _).le, smul_eq_mul, he]
  exact ⟨h1, h2⟩

/-- **The log-partition function lies above its tangents.** The gradient of `log Z` at the
observation `y` is `Δ⁻¹` times the posterior mean at `y`. The prior has a first moment. -/
theorem log_gaussianChannelZ_sub_le (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {Δ : ℝ} (hΔ : 0 < Δ) (hμ : Integrable id μ) (y y' : EuclideanSpace ℝ ι) :
    log (gaussianChannelZ μ Δ⁻¹ y) - log (gaussianChannelZ μ Δ⁻¹ y') ≤
      Δ⁻¹ * ⟪∫ x, x ∂μ.tilted (fun x => Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2), y - y'⟫ := by
  have hlam : 0 ≤ Δ⁻¹ := (inv_pos.2 hΔ).le
  have hi := integrable_exp_mul_inner_sub μ hlam
  have he (x : EuclideanSpace ℝ ι) : Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2 + Δ⁻¹ * ⟪x, y' - y⟫ =
      Δ⁻¹ * ⟪x, y'⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2 := by rw [inner_sub_right]; ring
  have hx : Integrable (fun x : EuclideanSpace ℝ ι => x)
      (μ.tilted fun x => Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2) := by
    refine (integrable_tilted_iff (hi y) _).2 (hμ.bdd_smul (exp (Δ⁻¹ * ‖y‖ ^ 2 / 2))
      (hi y).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact mul_inner_sub_mul_norm_sq_le hlam x y
  have h := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp
    (a := fun x => Δ⁻¹ * ⟪x, y' - y⟫) (hi y) (by simpa only [he] using hi y')
    ((hx.inner_const _).const_mul _)
  simp only [he, integral_const_mul] at h
  simp only [real_inner_comm (y' - y)] at h
  rw [integral_inner hx, real_inner_comm] at h
  rw [gaussianChannelZ_def, gaussianChannelZ_def, ← neg_sub y' y, inner_neg_right]
  linarith

/-- The sum of a random variable `V` and an independent noise of law `γ` has the law `V(P) ∗ γ`, on
the product of the two probability spaces. -/
theorem hasLaw_add_prod_conv {Ω E : Type*} [MeasurableSpace Ω] [AddMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {P : Measure Ω} {V : Ω → E} (γ : Measure E) [SFinite γ]
    (hV : AEMeasurable V P) :
    HasLaw (fun p : Ω × E => V p.1 + p.2) (P.map V ∗ γ) (P.prod γ) := by
  refine ⟨hV.comp_fst.add measurable_snd.aemeasurable, ?_⟩
  have h := Measure.map_prod_map_of_aemeasurable P γ hV aemeasurable_id
  have hp : AEMeasurable (Prod.map V (id : E → E)) (P.prod γ) :=
    hV.comp_fst.prodMk measurable_snd.aemeasurable
  rw [Measure.map_id] at h
  rw [Measure.conv, h, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hp]
  rfl

/-- **Comparison of two priors.** Let `X` and `X'` be square-integrable on a probability space. Then
the free entropies of the Gaussian channels with the inputs `X` and `X'` satisfy
`F(X) - F(X') ≤ lam √(E‖X‖²) √(E‖X - X'‖²)`. Every coupling of the two priors can be used. -/
theorem gaussianChannelFreeEntropy_map_sub_le [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hX' : MemLp X' 2 P) {lam : ℝ} (hlam : 0 < lam) :
    gaussianChannelFreeEntropy (P.map X) lam - gaussianChannelFreeEntropy (P.map X') lam ≤
      lam * (√(∫ ω, ‖X ω‖ ^ 2 ∂P) * √(∫ ω, ‖X ω - X' ω‖ ^ 2 ∂P)) := by
  obtain ⟨Δ, hΔ, rfl⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ⁻¹ = lam := ⟨lam⁻¹, inv_pos.2 hlam, inv_inv lam⟩
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Δ • (1 : Matrix ι ι ℝ)) with hγ
  have hXm := hX.aestronglyMeasurable.aemeasurable
  have hXm' := hX'.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 ‹_›
  have : IsProbabilityMeasure (P.map X') := (Measure.isProbabilityMeasure_map_iff hXm').2 ‹_›
  have h2 : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX
  have h2' : MemLp id 2 (P.map X') := (memLp_map_measure_iff aestronglyMeasurable_id hXm').2 hX'
  have hobs {V : Ω → EuclideanSpace ℝ ι} (hV : AEMeasurable V P) := hasLaw_add_prod_conv γ hV
  set m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y =>
    ∫ x, x ∂(P.map X).tilted (fun x => Δ⁻¹ * ⟪x, y⟫ - Δ⁻¹ * ‖x‖ ^ 2 / 2) with hm
  have hms : StronglyMeasurable m := stronglyMeasurable_integral_tilted_inner_sub _ hΔ
  obtain ⟨hmi, hmle⟩ := integrable_and_integral_norm_sq_integral_tilted_le (P.map X) hΔ h2
  have hmL : MemLp (fun p : Ω × EuclideanSpace ℝ ι => m (X p.1 + p.2)) 2 (P.prod γ) :=
    (hobs hXm).memLp_comp ((memLp_two_iff_integrable_sq_norm hms.aestronglyMeasurable).2 hmi)
  have hd : MemLp (fun p : Ω × EuclideanSpace ℝ ι => X p.1 - X' p.1) 2 (P.prod γ) :=
    (hX.sub hX').comp_fst γ
  have hi := integrable_log_gaussianChannelZ (P.map X) hΔ h2
  have hi' := integrable_log_gaussianChannelZ_of_prior (P.map X) (P.map X') hΔ h2 h2'
  have hG := integral_log_gaussianChannelZ_le_of_prior (P.map X) (P.map X') hΔ h2 h2'
  have hsq : ∫ p, ‖m (X p.1 + p.2)‖ ^ 2 ∂P.prod γ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
    have h := (hobs hXm).integral_comp hmi.aestronglyMeasurable
    simp only [Function.comp_def] at h
    rw [h]
    exact hmle.trans_eq (integral_map hXm (by fun_prop))
  have hdq : ∫ p, ‖X p.1 - X' p.1‖ ^ 2 ∂P.prod γ = ∫ ω, ‖X ω - X' ω‖ ^ 2 ∂P :=
    integral_prod_fun_fst_of_isProbabilityMeasure P γ fun ω => ‖X ω - X' ω‖ ^ 2
  rw [gaussianChannelFreeEntropy_def, inv_inv, ← hγ, ← (hobs hXm).integral_comp
    hi.aestronglyMeasurable]
  rw [← (hobs hXm').integral_comp hi'.aestronglyMeasurable] at hG
  refine (sub_le_sub_left hG _).trans ?_
  rw [← integral_sub ((hobs hXm).integrable_comp hi) ((hobs hXm').integrable_comp hi')]
  have hin : Integrable (fun p : Ω × EuclideanSpace ℝ ι => ⟪m (X p.1 + p.2), X p.1 - X' p.1⟫)
      (P.prod γ) := MeasureTheory.MemLp.integrable_inner hmL hd
  calc _ ≤ ∫ p, Δ⁻¹ * ⟪m (X p.1 + p.2), X p.1 - X' p.1⟫ ∂P.prod γ := by
        refine integral_mono (((hobs hXm).integrable_comp hi).sub
          ((hobs hXm').integrable_comp hi')) (hin.const_mul _) fun p => ?_
        refine (log_gaussianChannelZ_sub_le (P.map X) hΔ (h2.integrable one_le_two)
          (X p.1 + p.2) (X' p.1 + p.2)).trans_eq ?_
        rw [add_sub_add_right_eq_sub]
    _ ≤ _ := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hlam.le
        refine abs_integral_inner_le_of_integral_norm_sq_le hmL hd (sqrt_nonneg _) (sqrt_nonneg _)
          ?_ ?_
        · rwa [sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        · rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _), hdq]

section Separable

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {ν : Measure α} [IsProbabilityMeasure ν]
  {u u' : K → α → ℝ}

/-- **Comparison of two families of features** of a separable channel, for square-integrable
features `u k` and `u' k` with the same strengths `a k`. -/
theorem separableFreeEntropy_sub_le (hu : ∀ k, Measurable (u k)) (hu' : ∀ k, Measurable (u' k))
    (h2 : ∀ k, MemLp (u k) 2 ν) (h2' : ∀ k, MemLp (u' k) 2 ν) (a : K → ℝ) :
    separableFreeEntropy ν a u - separableFreeEntropy ν a u' ≤
      √(∑ k, a k ^ 2 * ∫ x, u k x ^ 2 ∂ν) * √(∑ k, a k ^ 2 * ∫ x, (u k x - u' k x) ^ 2 ∂ν) := by
  classical
  have key {v : K → α → ℝ} (hv : ∀ k, Measurable (v k)) (hv2 : ∀ k, MemLp (v k) 2 ν) :
      separableFreeEntropy ν a v =
        gaussianChannelFreeEntropy (ν.map fun x => WithLp.toLp 2 fun k => a k * v k x) 1 := by
    rw [gaussianChannelFreeEntropy_map_toLp (u := fun k x => a k * v k x)
      (fun k => (hv k).const_mul _) (fun k => (hv2 k).const_mul _) one_pos]
    exact separableFreeEntropy_congr_mul ν fun k x => by rw [sqrt_one, one_mul]
  have hL {v : K → α → ℝ} (hv2 : ∀ k, MemLp (v k) 2 ν) :
      MemLp (fun x => WithLp.toLp 2 fun k => a k * v k x) 2 ν :=
    MemLp.of_eval_piLp fun k => (hv2 k).const_mul (a k)
  have hsq {v : K → α → ℝ} (hv2 : ∀ k, MemLp (v k) 2 ν) :
      ∫ x, ∑ k, (a k * v k x) ^ 2 ∂ν = ∑ k, a k ^ 2 * ∫ x, v k x ^ 2 ∂ν := by
    simp only [mul_pow]
    rw [integral_finsetSum _ fun k _ => (hv2 k).integrable_sq.const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have h := gaussianChannelFreeEntropy_map_sub_le (hL h2) (hL h2') one_pos
  rw [← key hu h2, ← key hu' h2', one_mul] at h
  simp only [← WithLp.toLp_sub, EuclideanSpace.real_norm_sq_eq, Pi.sub_apply, ← mul_sub] at h
  rwa [hsq h2, hsq (v := fun k x => u k x - u' k x) fun k => (h2 k).sub (h2' k)] at h

/-- The two-sided form of `separableFreeEntropy_sub_le`, for two families of features with the bound
`M` of the weighted second moments and the bound `D` of the weighted squared distance. -/
theorem abs_separableFreeEntropy_sub_le (hu : ∀ k, Measurable (u k)) (hu' : ∀ k, Measurable (u' k))
    (h2 : ∀ k, MemLp (u k) 2 ν) (h2' : ∀ k, MemLp (u' k) 2 ν) (a : K → ℝ) {M D : ℝ}
    (hM : ∑ k, a k ^ 2 * ∫ x, u k x ^ 2 ∂ν ≤ M) (hM' : ∑ k, a k ^ 2 * ∫ x, u' k x ^ 2 ∂ν ≤ M)
    (hD : ∑ k, a k ^ 2 * ∫ x, (u k x - u' k x) ^ 2 ∂ν ≤ D) :
    |separableFreeEntropy ν a u - separableFreeEntropy ν a u'| ≤ √M * √D := by
  refine abs_sub_le_iff.2 ⟨(separableFreeEntropy_sub_le hu hu' h2 h2' a).trans (by gcongr),
    (separableFreeEntropy_sub_le hu' hu h2' h2 a).trans ?_⟩
  simp only [fun k x => sub_sq_comm (u' k x) (u k x)]
  gcongr

/-- **The scalar channel as a separable channel with one feature** `X`, which is square-integrable.
-/
theorem scalarChannelFreeEntropy_map_eq {X : α → ℝ} (hX : Measurable X) (h2 : MemLp X 2 ν) {s : ℝ}
    (hs : 0 ≤ s) :
    scalarChannelFreeEntropy (ν.map X) s =
      separableFreeEntropy ν (fun _ : Unit => √s) fun _ => X := by
  have : IsProbabilityMeasure (ν.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hm2 : MemLp (fun x : ℝ => x) 2 (ν.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2 h2
  have hZm : Measurable fun y => log (Z[ν.map X, s, y]) :=
    (StronglyMeasurable.integral_prod_right' (ν := ν.map X)
      (f := fun q : ℝ × ℝ => exp (√s * q.2 * q.1 - s * q.2 ^ 2 / 2))
      (by fun_prop : Measurable _).stronglyMeasurable).measurable.log
  have hy : MemLp (fun p : ℝ × ℝ => √s * p.1 + p.2) 2 ((ν.map X).prod (gaussianReal 0 1)) :=
    ((hm2.comp_fst _).const_mul _).add ((memLp_id_gaussianReal 2).comp_snd _)
  have hi : Integrable (fun p : ℝ × ℝ => log (Z[ν.map X, s, (√s * p.1 + p.2)]))
      ((ν.map X).prod (gaussianReal 0 1)) := by
    refine ((((hy.integrable_sq.div_const 2).add (((hy.integrable one_le_two).abs.const_mul
      (√s)).mul_const (∫ x, |x| ∂ν.map X))).add (integrable_const
        (s * (∫ x, x ^ 2 ∂ν.map X) / 2)))).mono' (hZm.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    exact abs_log_scalarChannelZ_le hm2.integrable_sq hs _
  rw [scalarChannelFreeEntropy_def, integral_prod _ hi, integral_map hX.aemeasurable
    hi.integral_prod_left.aestronglyMeasurable, separableFreeEntropy_def]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have hsep (z : Unit → ℝ) : separableLogZ ν (fun _ : Unit => √s) (fun _ => X) ξ z =
      log (Z[ν.map X, s, (√s * X ξ + z ())]) := by
    rw [separableLogZ_def, integral_map hX.aemeasurable (by fun_prop)]
    refine congrArg log (integral_congr_ae (ae_of_all _ fun x => congrArg exp ?_))
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_pow, sq_sqrt hs]
    ring
  simp only [hsep]
  exact ((measurePreserving_eval (fun _ : Unit => gaussianReal 0 1)
    ()).integral_comp_of_aestronglyMeasurable (g := fun z => log (Z[ν.map X, s, (√s * X ξ + z)]))
      (hZm.comp (by fun_prop)).aestronglyMeasurable).symm

/-- **Comparison of two scalar channels** with square-integrable inputs `X` and `X'`, whose second
moments are at most `M` and whose squared distance in `L²` is at most `D`. -/
theorem abs_scalarChannelFreeEntropy_map_sub_le {X X' : α → ℝ} (hX : Measurable X)
    (hX' : Measurable X') (h2 : MemLp X 2 ν) (h2' : MemLp X' 2 ν) {s : ℝ} (hs : 0 ≤ s) {M D : ℝ}
    (hM : ∫ x, X x ^ 2 ∂ν ≤ M) (hM' : ∫ x, X' x ^ 2 ∂ν ≤ M) (hD : ∫ x, (X x - X' x) ^ 2 ∂ν ≤ D) :
    |scalarChannelFreeEntropy (ν.map X) s - scalarChannelFreeEntropy (ν.map X') s| ≤
      s * (√M * √D) := by
  rw [scalarChannelFreeEntropy_map_eq hX h2 hs, scalarChannelFreeEntropy_map_eq hX' h2' hs]
  refine (abs_separableFreeEntropy_sub_le (fun _ => hX) (fun _ => hX') (fun _ => h2) (fun _ => h2')
    (fun _ : Unit => √s) (M := s * M) (D := s * D) ?_ ?_ ?_).trans_eq ?_
  · simpa [sq_sqrt hs] using mul_le_mul_of_nonneg_left hM hs
  · simpa [sq_sqrt hs] using mul_le_mul_of_nonneg_left hM' hs
  · simpa [sq_sqrt hs] using mul_le_mul_of_nonneg_left hD hs
  · rw [sqrt_mul hs, sqrt_mul hs, mul_mul_mul_comm, mul_self_sqrt hs]

end Separable

end ProbabilityTheory
