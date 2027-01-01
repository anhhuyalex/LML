/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.AdaptivePathPerturbation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelTwoSamples
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelUniformBounds
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SqrtAffine
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelDerivativeError

/-!
# The adaptive interpolation of a generalized linear model

The interpolating model at `θ = (t, a, b)` has a design whose entries have the variance
`(1 - t) / n`, a known noise of variance `a`, a side channel of strength `b`, and a hidden noise of
variance `ρ * t + 3 * s - a`, where `ρ` is the second moment of the prior and `s > 0` is small. At
`t = 0` it is close to the original model. At `t = 1` the design vanishes, and the model is a
product of scalar channels.

This file shows that the free entropy per coordinate satisfies the assumptions of the adaptive
interpolation method, where the slope of `a` is the mean overlap. The derivative along a path with
slopes `q` and `r` is `r * q / 2` up to an error which is bounded by the standard deviation of the
overlap plus a term that vanishes with the size.

## Main definitions

* `ProbabilityTheory.glmMeanOverlap`: the mean overlap of two samples of the posterior law.
* `ProbabilityTheory.glmOverlapVariance`: the variance of this overlap.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.isAdaptiveInterpolation_glm`: the assumptions of the
  adaptive interpolation method.
* `ProbabilityTheory.IsRegularOutputChannel.exists_forall_abs_glm_deriv_sub_le`: the error of the
  derivative.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4, Propositions 3 and 4.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {C m M : Y → ℝ}
  {μ : Measure ℝ} {A B : ℝ}

/-- The mean overlap of two samples of the posterior law of a generalized linear model with Gaussian
noise and a side channel. The parameters are those of `glmSideFreeEntropy`. -/
noncomputable def glmMeanOverlap (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : ℝ :=
  ∫ y, ∫ g, glmOverlapIntegrand μ (glmProductLikelihood f y) (glmParam φ c d σ g)
    ∂(Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1) ∂Measure.pi fun _ : κ => ν

theorem glmMeanOverlap_def (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : glmMeanOverlap κ ι μ ν f φ c d σ =
      ∫ y, ∫ g, glmOverlapIntegrand μ (glmProductLikelihood f y) (glmParam φ c d σ g)
        ∂(Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1) ∂Measure.pi fun _ : κ => ν :=
  (rfl)

/-- The variance of the overlap of two samples of the posterior law of a generalized linear model
with Gaussian noise and a side channel. -/
noncomputable def glmOverlapVariance (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : ℝ :=
  ∫ p, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i -
      glmMeanOverlap κ ι μ ν f φ c d σ) ^ 2 * twoSampleDensity
      (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => gaussianReal 0 1))
      (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p
    ∂((Measure.pi fun _ => ν).prod (Measure.pi fun _ => gaussianReal 0 1)).prod
      (Measure.prod
        (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ => gaussianReal 0 1))
        (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ => gaussianReal 0 1)))

theorem glmOverlapVariance_def (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : glmOverlapVariance κ ι μ ν f φ c d σ =
  ∫ p, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i -
      glmMeanOverlap κ ι μ ν f φ c d σ) ^ 2 * twoSampleDensity
      (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => gaussianReal 0 1))
      (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p
    ∂((Measure.pi fun _ => ν).prod (Measure.pi fun _ => gaussianReal 0 1)).prod
      (Measure.prod
        (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ => gaussianReal 0 1))
        (Measure.prod (Measure.pi fun _ : ι => μ) (Measure.pi fun _ => gaussianReal 0 1))) := (rfl)

namespace IsRegularOutputChannel

variable [SigmaFinite ν] [IsProbabilityMeasure μ] (hf : IsRegularOutputChannel ν f C m M)
  {κ ι : Type*} [Fintype κ] [Fintype ι]
include hf

/-- The free entropy is a continuous function of the standard deviations. -/
theorem continuous_glmSideFreeEntropy (hB : ∀ᵐ x ∂μ, |x| ≤ B) :
    Continuous fun v : ℝ × ℝ × ℝ × ℝ =>
      glmSideFreeEntropy κ ι μ ν f v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  simp only [glmSideFreeEntropy_def]
  exact continuous_integral_integral_mul_log_glm hB
    (measurable_glmProductLikelihood hf.measurable_density)
    (fun y => (hasLogBoundedDerivs_prod_mul_exp fun k =>
      hf.hasLogBoundedDerivs (y k)).contDiff.continuous)
    (fun y => Finset.prod_pos fun k _ => hf.lower_pos (y k))
    (glmProductLikelihood_mem_Icc hf.lower_pos hf.mem_Icc)
    (fun y => prod_mul_one_add_abs_log_le (fun k => hf.lower_pos (y k)) fun k => hf.upper_pos (y k))
    (.fintype_prod fun _ => (integrable_glm_bounds hf.measurable_derivBound hf.measurable_upper
      hf.derivBound_nonneg (fun y => (hf.upper_pos y).le) hf.integrable_sq_mul).2.2.2)

/-- The mean overlap is a continuous function of the standard deviations. -/
theorem continuous_glmMeanOverlap (hB : ∀ᵐ x ∂μ, |x| ≤ B) :
    Continuous fun v : ℝ × ℝ × ℝ × ℝ =>
      glmMeanOverlap κ ι μ ν f v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  simp only [glmMeanOverlap_def]
  exact continuous_integral_integral_glmOverlapIntegrand hB
    (measurable_glmProductLikelihood hf.measurable_density)
    (fun y => (hasLogBoundedDerivs_prod_mul_exp fun k =>
      hf.hasLogBoundedDerivs (y k)).contDiff.continuous)
    (fun y => Finset.prod_pos fun k _ => hf.lower_pos (y k))
    (glmProductLikelihood_mem_Icc hf.lower_pos hf.mem_Icc)
    (.fintype_prod fun _ => hf.integrable_upper)

/-- The derivative of the free entropy per coordinate of the interpolating model at `θ`, if the
second and the third coordinate of `θ` have the derivatives `v.2.1` and `v.2.2`. The side channel
has the signal-to-noise ratio `γ + θ.2.2`. -/
theorem hasDerivAt_glmSideFreeEntropy [DecidableEq κ] [Nonempty ι] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {ρ s γ : ℝ} {θ : ℝ × ℝ × ℝ} (ht : θ.1 < 1) (ha : 0 < θ.2.1) (hb : 0 < γ + θ.2.2)
    (he : 0 < ρ * θ.1 + 3 * s - θ.2.1) {v : ℝ × ℝ × ℝ} (hv : v.1 = 1) :
    HasDerivAt (fun h : ℝ => (Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f
        √((1 - (θ + h • v).1) / Fintype.card ι) √(θ + h • v).2.1
        √(γ + (θ + h • v).2.2) √(ρ * (θ + h • v).1 + 3 * s - (θ + h • v).2.1))
      ((Fintype.card ι : ℝ)⁻¹ * ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
        glmEntropyDeriv μ (glmProductLikelihood f y) (-(2 * (Fintype.card ι : ℝ))⁻¹)
          (v.2.1 / 2) (v.2.2 / 2) ((ρ - v.2.1) / 2) (glmParam √((1 - θ.1) / Fintype.card ι) √θ.2.1
            √(γ + θ.2.2) √(ρ * θ.1 + 3 * s - θ.2.1) g)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν) 0 := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h1 := hasDerivAt_sqrt_add_mul (u := (1 - θ.1) / Fintype.card ι) (t := 0)
    (v := -(Fintype.card ι : ℝ)⁻¹) (by simpa using div_pos (sub_pos.2 ht) hn)
  have h2 := hasDerivAt_sqrt_add_mul (u := θ.2.1) (t := 0) (v := v.2.1) (by simpa using ha)
  have h3 := hasDerivAt_sqrt_add_mul (u := γ + θ.2.2) (t := 0) (v := v.2.2) (by simpa using hb)
  have h4 := hasDerivAt_sqrt_add_mul (u := ρ * θ.1 + 3 * s - θ.2.1) (t := 0) (v := ρ - v.2.1)
    (by simpa using he)
  have h := hasDerivAt_integral_integral_mul_log_glm_product (κ := κ) (ι := ι) hB
    hf.measurable_density hf.hasLogBoundedDerivs hf.lower_pos hf.mem_Icc hf.integrable_sq_mul
    h1.1 h1.2.1 h2.1 h2.2.1 h3.1 h3.2.1 h4.1 h4.2.1
  rw [h1.2.2, h2.2.2, h3.2.2, h4.2.2] at h
  simp only [← glmSideFreeEntropy_def, zero_mul, add_zero] at h
  have e1 (h : ℝ) : (1 - (θ.1 + h)) / Fintype.card ι =
      (1 - θ.1) / Fintype.card ι + h * -(Fintype.card ι : ℝ)⁻¹ := by ring
  have e2 (h : ℝ) : ρ * (θ.1 + h) + 3 * s - (θ.2.1 + h * v.2.1) =
      ρ * θ.1 + 3 * s - θ.2.1 + h * (ρ - v.2.1) := by ring
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hv, mul_one,
    e1, e2, ← add_assoc]
  rw [show -(2 * (Fintype.card ι : ℝ))⁻¹ = -(Fintype.card ι : ℝ)⁻¹ / 2 by
    rw [mul_inv]; ring]
  exact h.const_mul _

/-- **The adaptive interpolation of a generalized linear model.** The value is the free entropy per
coordinate, and the slope of the variance of the known noise is the mean overlap. The side channel
has the signal-to-noise ratio `γ` in addition to the one of the interpolation. -/
theorem isAdaptiveInterpolation_glm [DecidableEq κ] [Nonempty ι] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (R : ℝ) {s γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) :
    IsAdaptiveInterpolation
      (fun θ => (Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f
        √((1 - θ.1) / Fintype.card ι) √θ.2.1 √(γ + θ.2.2)
        √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1))
      (fun θ v => (Fintype.card ι : ℝ)⁻¹ * ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
        glmEntropyDeriv μ (glmProductLikelihood f y) (-(2 * (Fintype.card ι : ℝ))⁻¹)
          (v.2.1 / 2) (v.2.2 / 2) ((∫ x, x ^ 2 ∂μ - v.2.1) / 2)
          (glmParam √((1 - θ.1) / Fintype.card ι) √θ.2.1 √(γ + θ.2.2)
            √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1) g)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν)
      (fun θ => glmMeanOverlap κ ι μ ν f √((1 - θ.1) / Fintype.card ι) √θ.2.1
        √(γ + θ.2.2) √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1)) (∫ x, x ^ 2 ∂μ) R s := by
  have hσ {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ adaptiveRegion s (∫ x, x ^ 2 ∂μ) R) :
      s ≤ (∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1 := by
    linarith [hθ.2.1.2, mul_comm θ.1 (∫ x, x ^ 2 ∂μ)]
  have hP : Continuous fun θ : ℝ × ℝ × ℝ => (√((1 - θ.1) / Fintype.card ι), √θ.2.1,
      √(γ + θ.2.2), √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1)) := by fun_prop
  have hm := measurable_glmProductLikelihood (κ := κ) hf.measurable_density
  have hh := glmProductLikelihood_mem_Icc (κ := κ) hf.lower_pos hf.mem_Icc
  have hp (y : κ → Y) : 0 < ∏ k, m (y k) := Finset.prod_pos fun k _ => hf.lower_pos (y k)
  have hM : Integrable (fun y : κ → Y => ∏ k, M (y k)) (Measure.pi fun _ => ν) :=
    .fintype_prod fun _ => hf.integrable_upper
  have hH (y : κ → Y) := hasLogBoundedDerivs_prod_mul_exp fun k => hf.hasLogBoundedDerivs (y k)
  refine ⟨((hf.continuous_glmSideFreeEntropy hB).comp hP |>.const_mul _).continuousOn, ?_,
    fun θ hθ ht v hv => hf.hasDerivAt_glmSideFreeEntropy hB ht.2 (hs.trans_le hθ.2.1.1)
      (add_pos_of_nonneg_of_pos hγ (hs.trans_le hθ.2.2.1)) (hs.trans_le (hσ hθ)) hv.1,
    ((hf.continuous_glmMeanOverlap hB).comp hP).measurable, fun θ _ => ?_,
    fun t a b a' b' h h' ha hb => ?_⟩
  · refine (Continuous.const_mul ?_ _).continuousOn
    exact (continuous_integral_integral_glmEntropyDeriv (κ := κ) (ι := ι) hB hm hH hp hh
      (glm_product_bound_le hf.derivBound_nonneg hf.lower_pos hf.upper_pos)
      ((Integrable.fintype_prod fun _ => hf.integrable_sq_mul.const_mul 16).const_mul 25)).comp
      (f := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ((-(2 * (Fintype.card ι : ℝ))⁻¹, p.2.2.1 / 2,
        p.2.2.2 / 2, (∫ x, x ^ 2 ∂μ - p.2.2.1) / 2), (√((1 - p.1.1) / Fintype.card ι), √p.1.2.1,
          √(γ + p.1.2.2), √((∫ x, x ^ 2 ∂μ) * p.1.1 + 3 * s - p.1.2.1)))) (by fun_prop)
  · rw [glmMeanOverlap_def]
    exact integral_integral_glmOverlapIntegrand_mem_Icc hB hm
      (fun y => (hH y).contDiff.continuous) hp hh hM
      (integral_glmProductLikelihood_eq hf.integral_eq_one) _ _ _ _
  · simp only [glmMeanOverlap_def]
    have ha0 : 0 ≤ a := hs.le.trans h.2.1.1
    have hb0 : 0 ≤ γ + b := add_nonneg hγ (hs.le.trans h.2.2.1)
    have hb' : γ + b ≤ γ + b' := by linarith
    refine integral_integral_glmOverlapIntegrand_mono hB hm (fun y => (hH y).contDiff.continuous)
      hp hh hM (fun y u => ?_) ?_ ?_ ?_
    · simp [glmProductLikelihood_def]
    · rw [sq_sqrt ha0, sq_sqrt (ha0.trans ha)]
      exact ha
    · rw [sq_sqrt hb0, sq_sqrt (hb0.trans hb')]
      exact hb'
    · rw [sq_sqrt ha0, sq_sqrt (ha0.trans ha), sq_sqrt (hs.le.trans (hσ h)),
        sq_sqrt (hs.le.trans (hσ h'))]
      ring

omit [Fintype κ] [Fintype ι] in
/-- **The error of the derivative, uniformly in the size.** Let the derivatives of the variance of
the known noise and of the strength of the side channel be the mean overlap `q` and `r`. Then the
derivative of the free entropy per coordinate is `r * q / 2`, up to a constant times the standard
deviation of the overlap plus the inverse square root of the number of coordinates. -/
theorem exists_forall_abs_glm_deriv_sub_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A) {D : ℝ}
    (hD : 0 ≤ D) (R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (κ ι : Type*) [Fintype κ] [Fintype ι] [DecidableEq κ]
      [Nonempty ι], (Fintype.card κ : ℝ) ≤ A * Fintype.card ι →
      ∀ φ c d σ r : ℝ, Fintype.card ι * φ ^ 2 ≤ 1 → d ^ 2 ≤ D → r ∈ Icc 0 R →
      |(Fintype.card ι : ℝ)⁻¹ * ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
        glmEntropyDeriv μ (glmProductLikelihood f y) (-(2 * (Fintype.card ι : ℝ))⁻¹)
          (glmMeanOverlap κ ι μ ν f φ c d σ / 2) (r / 2)
          ((∫ x, x ^ 2 ∂μ - glmMeanOverlap κ ι μ ν f φ c d σ) / 2) (glmParam φ c d σ g)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂(Measure.pi fun _ => ν) -
        1 / 2 * r * glmMeanOverlap κ ι μ ν f φ c d σ| ≤
        K * (√(glmOverlapVariance κ ι μ ν f φ c d σ) + √((Fintype.card ι : ℝ)⁻¹)) := by
  obtain ⟨V, hV0, hV⟩ := hf.exists_forall_variance_log_glmPartition_le hB hA hD
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y, C y ^ 4 * M y ∂ν := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ y, (1 + C y) ^ 2 * M y ∂ν := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun y =>
    mul_nonneg ((even_two_mul 2).pow_nonneg _) (hf.upper_pos y).le
  have hJ0 : 0 ≤ J := hJ ▸ integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hf.upper_pos y).le
  have hv := variance_nonneg (fun x : ℝ => x ^ 2) μ
  refine ⟨√(2 * (A ^ 2 * I + R ^ 2)) + √(A * J * Var[fun x => x ^ 2; μ] * V), by positivity,
    fun κ ι _ _ _ _ hκ φ c d σ r hφ hd hr => ?_⟩
  obtain ⟨hL, hV⟩ := hV κ ι hκ φ c d σ hφ hd
  have h := abs_integral_integral_glmEntropyDeriv_sub_le hB hf.measurable_density
    hf.measurable_derivBound hf.measurable_upper hf.hasLogBoundedDerivs hf.lower_pos hf.mem_Icc
    hf.integral_eq_one hf.integrable_sq_mul hf.integrable_pow_four_mul φ c d σ
    (glmMeanOverlap κ ι μ ν f φ c d σ) r hL
  rw [← glmOverlapVariance_def, ← hI, ← hJ] at h
  generalize glmMeanOverlap κ ι μ ν f φ c d σ = q at h ⊢
  generalize glmOverlapVariance κ ι μ ν f φ c d σ = O at h ⊢
  generalize ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ, glmEntropyDeriv μ (glmProductLikelihood f y)
    (-(2 * (Fintype.card ι : ℝ))⁻¹) (q / 2) (r / 2) ((∫ x, x ^ 2 ∂μ - q) / 2) (glmParam φ c d σ g)
      ∂(Measure.pi fun _ => gaussianReal 0 1) ∂(Measure.pi fun _ => ν) = X at h ⊢
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card ι : ℝ) = n at h hκ hV hn ⊢
  have hκ0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have h1 : √(O * (2 * ((Fintype.card κ : ℝ) ^ 2 * I + (n * |r|) ^ 2))) ≤
      n * (√O * √(2 * (A ^ 2 * I + R ^ 2))) := by
    rw [sqrt_mul' _ (by positivity), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    rw [← sqrt_sq hn.le, ← sqrt_mul (sq_nonneg _), sqrt_sq hn.le]
    refine sqrt_le_sqrt ?_
    have e1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 hκ 2) hI0
    have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) (sq_nonneg n)
    rw [mul_pow, sq_abs]
    linarith
  have h2 {W : ℝ} (hW : W ≤ V * n) :
      √((Fintype.card κ * J) * (n⁻¹ * Var[fun x => x ^ 2; μ]) * W) ≤
        n * (√(A * J * Var[fun x => x ^ 2; μ] * V) * √n⁻¹) := by
    rw [← sqrt_mul (by positivity), ← sqrt_sq hn.le, ← sqrt_mul (sq_nonneg _), sqrt_sq hn.le]
    refine sqrt_le_sqrt ?_
    calc _ ≤ (Fintype.card κ * J) * (n⁻¹ * Var[fun x => x ^ 2; μ]) * (V * n) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ (A * n * J) * (n⁻¹ * Var[fun x => x ^ 2; μ]) * (V * n) := by gcongr
      _ = _ := by field_simp
  have h4 : n⁻¹ * X - 1 / 2 * r * q = n⁻¹ * (X - n * r * q / 2) := by field_simp
  rw [h4, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
  have h5 : 0 ≤ n * (√O * √(A * J * Var[fun x => x ^ 2; μ] * V)) := by positivity
  have h6 : 0 ≤ n * (√(2 * (A ^ 2 * I + R ^ 2)) * √n⁻¹) := by positivity
  have h7 : 0 ≤ n * (√O * √(2 * (A ^ 2 * I + R ^ 2))) := by positivity
  have h8 : 0 ≤ n * (√(A * J * Var[fun x => x ^ 2; μ] * V) * √n⁻¹) := by positivity
  linarith [h2 hV]

end IsRegularOutputChannel

end ProbabilityTheory
