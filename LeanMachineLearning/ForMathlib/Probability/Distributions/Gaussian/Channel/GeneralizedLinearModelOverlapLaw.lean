/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.TwoSampleDensity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelInterpolation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelTwoSamples
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The law of the overlap in a generalized linear model

The overlap of a generalized linear model is the normalized inner product of the signal and a sample
of its posterior law. This file defines its law, as a probability measure on the real line, and
shows that the moments of this law are nonnegative and nondecreasing in the strength of the side
channel.

## Main definitions

* `ProbabilityTheory.glmOverlapLaw`: the law of the overlap.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_glmOverlapLaw`: it is a probability measure for every
  measurable channel, also for observations without noise.
* `ProbabilityTheory.integral_glmOverlapLaw`: integrals under this law, for positive likelihoods.
* `ProbabilityTheory.IsRegularOutputChannel.integral_id_glmOverlapLaw`,
  `ProbabilityTheory.IsRegularOutputChannel.integral_sq_sub_glmOverlapLaw`: the mean and the
  variance are `glmMeanOverlap` and `glmOverlapVariance`.
* `ProbabilityTheory.IsRegularOutputChannel.integral_pow_glmOverlapLaw_nonneg_and_mono`: the
  moments are nonnegative, and nondecreasing in the strength of the side channel.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Sections 4 and 5.3.
-/

public section

open MeasureTheory Real Set TauCeti

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y]

/-- **The law of the overlap of a generalized linear model**: the law of `n⁻¹ * ∑ i, X i * x i`,
where `X` is the signal and `x` is a sample of the posterior law of the signal given the
observations. The pair `(X, x)` is described by the density of two samples `twoSampleDensity`, so
that the likelihood can be zero, as for observations without noise. The parameters are those of
`glmSideFreeEntropy`. -/
noncomputable def glmOverlapLaw (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : Measure ℝ :=
  ((((Measure.pi fun _ : κ => ν).prod (Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1)).prod
    (((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1)).prod
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1)))).withDensity
    fun p => ENNReal.ofReal (twoSampleDensity
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      (fun z ξ => glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p)).map
    fun p => (Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i

section General

variable {ν : Measure Y} {f : Y → ℝ → ℝ} {μ : Measure ℝ} {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

theorem glmOverlapLaw_def (φ c d σ : ℝ) : glmOverlapLaw κ ι μ ν f φ c d σ =
    ((((Measure.pi fun _ : κ => ν).prod γ).prod (Measure.prod 𝒫 𝒫)).withDensity fun p =>
      ENNReal.ofReal (twoSampleDensity 𝒫 (fun z ξ => glmProductLikelihood f z.1
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p)).map
      fun p => (Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i := (rfl)

/-- If the coordinates of the signal are bounded by `B`, then the overlap is bounded by `B ^ 2`. -/
theorem ae_abs_le_glmOverlapLaw [IsProbabilityMeasure μ] {B : ℝ} (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (φ c d σ : ℝ) : ∀ᵐ x ∂glmOverlapLaw κ ι μ ν f φ c d σ, |x| ≤ B ^ 2 := by
  rw [glmOverlapLaw_def, ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h1 := ae_forall_abs_eval_fst_le (ι := ι)
    (ν := Measure.pi fun _ : κ => gaussianReal 0 1) hB
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h1),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h1)] with p hp hq
  have h := Finset.abs_sum_le_sum_abs (fun i => p.2.1.1 i * p.2.2.1 i) Finset.univ
  have h2 := h.trans (Finset.sum_le_card_nsmul _ _ (B * B) fun i _ =>
    abs_mul_le_mul_of_abs_le (hp i) (hq i))
  rw [nsmul_eq_mul, Finset.card_univ, ← sq] at h2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)]
  exact inv_mul_le_of_le_mul₀ (by positivity) (sq_nonneg B) h2

/-- The likelihood is measurable and not negative. -/
private theorem measurable_and_nonneg_likelihood (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, 0 ≤ f y s) (φ c d σ : ℝ) :
    Measurable (Function.uncurry fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))
      (ξ : (ι → ℝ) × (κ → ℝ)) =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) ∧
    ∀ (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (ξ : (ι → ℝ) × (κ → ℝ)),
      0 ≤ glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2)) := by
  constructor
  · have h := measurable_glmProductLikelihood (κ := κ) hfm
    simp only [Function.uncurry_def]
    fun_prop
  · intro z ξ
    rw [glmProductLikelihood_def]
    exact mul_nonneg (Finset.prod_nonneg fun k _ => hf _ _) (exp_pos _).le

variable [SigmaFinite ν] [IsProbabilityMeasure μ]

/-- The law of the overlap is a probability measure, for every measurable channel. -/
theorem isProbabilityMeasure_glmOverlapLaw (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, 0 ≤ f y s) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c d σ : ℝ) :
    IsProbabilityMeasure (glmOverlapLaw κ ι μ ν f φ c d σ) := by
  have hJ := isProbabilityMeasure_glmJointLaw (κ := κ) (ι := ι) (μ := μ) hfm hf h1 φ c d σ
  have hT := measurePreserving_glmJointLaw (κ := κ) (ι := ι) (ν := ν) (μ := μ) hfm φ c d σ
  rw [← hT.map_eq, Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable] at hJ
  obtain ⟨hLm, hL⟩ := measurable_and_nonneg_likelihood (κ := κ) (ι := ι) hfm hf φ c d σ
  have h := isProbabilityMeasure_withDensity_twoSampleDensity hLm hL hJ
  rw [glmOverlapLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 h

/-- **Integrals under the law of the overlap** are means over the joint law of the model and the
posterior law, if the likelihood is positive. -/
theorem integral_glmOverlapLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 < f y s) {g : ℝ → E}
    (hgm : StronglyMeasurable g) {φ c d σ : ℝ}
    (hg : Integrable g (glmOverlapLaw κ ι μ ν f φ c d σ)) :
    ∫ x, g x ∂glmOverlapLaw κ ι μ ν f φ c d σ =
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), g ((Fintype.card ι : ℝ)⁻¹ * ∑ i, z.1.2.1 i * ξ.1 i)
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c d σ := by
  obtain ⟨hLm, hL0⟩ := measurable_and_nonneg_likelihood (κ := κ) (ι := ι) hfm
    (fun y s => (hf y s).le) φ c d σ
  have hD := (measurable_twoSampleDensity (μ := 𝒫) hLm).ennreal_ofReal
  have hov : Measurable fun p : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ×
      (((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ))) =>
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i := by fun_prop
  rw [glmOverlapLaw_def] at hg ⊢
  rw [integrable_map_measure hgm.aestronglyMeasurable hov.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hD (by simp)] at hg
  rw [integral_map hov.aemeasurable hgm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hD (by simp)]
  simp only [ENNReal.toReal_ofReal (twoSampleDensity_nonneg hL0 _), Function.comp_apply] at hg ⊢
  exact (integral_integral_tilted_glmJointLaw_eq hfm hf φ c d σ
    (F := fun p => g ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.1.1 i * p.2.1 i))
    (hgm.comp_measurable (by fun_prop)) hg).symm

end General

namespace IsRegularOutputChannel

variable {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ} {C m M : Y → ℝ} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {B : ℝ} (hf : IsRegularOutputChannel ν f C m M)
  (hB : ∀ᵐ x ∂μ, |x| ≤ B) {κ ι : Type*} [Fintype κ] [Fintype ι]
include hf hB

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- The moments of the overlap as means over the joint law of the model and the posterior law. -/
private theorem integral_pow_glmOverlapLaw (φ c d σ : ℝ) (k : ℕ) :
    ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c d σ = ((Fintype.card ι : ℝ)⁻¹) ^ k *
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), (∑ i, z.1.2.1 i * ξ.1 i) ^ k
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c d σ := by
  have := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ) (ι := ι)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one φ c d σ
  rw [integral_glmOverlapLaw hf.measurable_density hf.density_pos (by fun_prop)
    (integrable_pow_of_ae_abs_le (ae_abs_le_glmOverlapLaw hB φ c d σ) k)]
  simp only [mul_pow, integral_const_mul]

/-- **The moments of the overlap are nonnegative, and nondecreasing in the strength of the side
channel.** -/
theorem integral_pow_glmOverlapLaw_nonneg_and_mono (φ c σ : ℝ) {d e : ℝ} (hde : |d| ≤ e) (k : ℕ) :
    0 ≤ ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c d σ ∧
      ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c d σ ≤
        ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c e σ := by
  obtain ⟨h1, h2⟩ := integral_integral_tilted_glm_overlap_pow_nonneg_and_mono (κ := κ) (ι := ι)
    (hB.exists.elim fun x hx => (abs_nonneg x).trans hx) hB hf.measurable_density
    hf.density_pos (fun y s => (hf.mem_Icc y s).2)
    hf.integral_eq_one φ c σ hde k
  simp only [hf.integral_pow_glmOverlapLaw hB]
  exact ⟨mul_nonneg (by positivity) h1, mul_le_mul_of_nonneg_left h2 (by positivity)⟩

/-- The mean of the law of the overlap is the mean overlap. -/
theorem integral_id_glmOverlapLaw [Nonempty ι] (φ c d σ : ℝ) :
    ∫ x, x ∂glmOverlapLaw κ ι μ ν f φ c d σ = glmMeanOverlap κ ι μ ν f φ c d σ := by
  have h := hf.integral_pow_glmOverlapLaw (κ := κ) (ι := ι) hB φ c d σ 1
  simp only [pow_one] at h
  rw [h, glmMeanOverlap_def, integral_glmOverlapIntegrand_eq_inv_card_mul hB hf.measurable_density
    (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos hf.mem_Icc
    hf.integrable_upper]

/-- The variance of the law of the overlap is the variance of the overlap of two samples of the
posterior law. This is the Nishimori identity. -/
theorem integral_sq_sub_glmOverlapLaw [Nonempty ι] (φ c d σ : ℝ) :
    ∫ x, (x - ∫ y, y ∂glmOverlapLaw κ ι μ ν f φ c d σ) ^ 2 ∂glmOverlapLaw κ ι μ ν f φ c d σ =
      glmOverlapVariance κ ι μ ν f φ c d σ := by
  have := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ) (ι := ι)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one φ c d σ
  have hb := ae_abs_le_glmOverlapLaw (ν := ν) (f := f) (κ := κ) (ι := ι) hB φ c d σ
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hi : Integrable (fun x => (x - glmMeanOverlap κ ι μ ν f φ c d σ) ^ 2)
      (glmOverlapLaw κ ι μ ν f φ c d σ) :=
    integrable_pow_of_ae_norm_le (by fun_prop) (hb.mono fun x hx =>
      (norm_sub_le _ _).trans (add_le_add_left hx _)) 2
  have hm := integral_glmOverlapIntegrand_eq_inv_card_mul (κ := κ) (ι := ι) hB
    hf.measurable_density (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos
    hf.mem_Icc hf.integrable_upper φ c d σ
  rw [hf.integral_id_glmOverlapLaw hB,
    integral_glmOverlapLaw hf.measurable_density hf.density_pos (by fun_prop) hi]
  simp only [glmOverlapVariance_def, glmMeanOverlap_def]
  rw [integral_sq_overlap_sub_mul_twoSampleDensity_eq hB hf.measurable_density
      (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos hf.mem_Icc
      hf.integrable_upper, hm]
  simp only [← mul_sub, mul_pow, integral_const_mul, inv_pow]

end IsRegularOutputChannel

end ProbabilityTheory
