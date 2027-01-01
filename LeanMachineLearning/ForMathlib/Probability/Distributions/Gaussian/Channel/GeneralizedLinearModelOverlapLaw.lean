/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelInterpolation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapConcentration
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The law of the overlap in a generalized linear model

The overlap of a generalized linear model is the normalized inner product of the signal and a sample
of its posterior law. This file defines its law, as a probability measure on the real line, and
shows that the moments of this law are nonnegative and nondecreasing in the strength of the side
channel.

## Main definitions

* `ProbabilityTheory.glmOverlapLaw`: the law of the overlap.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.integral_glmOverlapLaw`: integrals under this law.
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
observations. The parameters are those of `glmSideFreeEntropy`. -/
noncomputable def glmOverlapLaw (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : Measure ℝ :=
  (glmJointLaw (κ := κ) (ι := ι) ν f μ φ c d σ).bind fun z =>
    (((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1)).tilted fun ξ =>
      log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)))).map
        fun ξ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, z.1.2.1 i * ξ.1 i

theorem glmOverlapLaw_def (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : glmOverlapLaw κ ι μ ν f φ c d σ =
  (glmJointLaw (κ := κ) (ι := ι) ν f μ φ c d σ).bind fun z =>
    (((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1)).tilted fun ξ =>
      log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)))).map
        fun ξ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, z.1.2.1 i * ξ.1 i := (rfl)

/-- The overlap is a measurable function of the data and the sample. -/
private theorem measurable_overlap {κ ι : Type*} [Fintype ι] :
    Measurable (Function.uncurry fun (z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y))
      (ξ : (ι → ℝ) × (κ → ℝ)) => (Fintype.card ι : ℝ)⁻¹ * ∑ i, z.1.2.1 i * ξ.1 i) := by
  simp only [Function.uncurry_def]
  fun_prop

namespace IsRegularOutputChannel

variable {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ} {C m M : Y → ℝ} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {B : ℝ} (hf : IsRegularOutputChannel ν f C m M)
  (hB : ∀ᵐ x ∂μ, |x| ≤ B) {κ ι : Type*} [Fintype κ] [Fintype ι]
include hf

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

omit [SigmaFinite ν] [IsProbabilityMeasure μ] in
/-- The posterior law is a measurable function of the data. -/
private theorem measurable_glmPosterior (φ c d σ : ℝ) :
    Measurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      Measure.tilted 𝒫 fun ξ =>
        log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))) := by
  have h := measurable_glmProductLikelihood (κ := κ) hf.measurable_density
  refine Measure.measurable_tilted _ ?_
  simp only [Function.uncurry_def]
  fun_prop

omit [SigmaFinite ν] [IsProbabilityMeasure μ] in
/-- **Integrals under the law of the overlap** are means over the joint law of the model and the
posterior law. -/
theorem integral_glmOverlapLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hgm : StronglyMeasurable g) {φ c d σ : ℝ}
    (hg : Integrable g (glmOverlapLaw κ ι μ ν f φ c d σ)) :
    ∫ x, g x ∂glmOverlapLaw κ ι μ ν f φ c d σ =
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), g ((Fintype.card ι : ℝ)⁻¹ * ∑ i, z.1.2.1 i * ξ.1 i)
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c d σ := by
  rw [glmOverlapLaw_def] at hg ⊢
  rw [Measure.integral_bind (Measure.measurable_map_of_measurable_of_measurable_uncurry
    (hf.measurable_glmPosterior φ c d σ) measurable_overlap).aemeasurable hg]
  exact integral_congr_ae (.of_forall fun z =>
    integral_map (by fun_prop) hgm.aestronglyMeasurable)

include hB

omit [SigmaFinite ν] in
/-- The posterior law is a probability measure. -/
private theorem isProbabilityMeasure_glmPosterior (y : κ → Y)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    IsProbabilityMeasure (Measure.tilted 𝒫 fun ξ =>
      log (glmProductLikelihood f y (glmStatistic ξ.1 ξ.2 p))) := by
  refine isProbabilityMeasure_tilted ?_
  have h0 (u) : 0 < glmProductLikelihood f y u :=
    (mul_pos (Finset.prod_pos fun k _ => hf.lower_pos (y k)) (exp_pos _)).trans_le
      (glmProductLikelihood_mem_Icc hf.lower_pos hf.mem_Icc y u).1
  simp only [exp_log (h0 _)]
  exact integrable_comp_glmStatistic hB (hasLogBoundedDerivs_prod_mul_exp fun k =>
      hf.hasLogBoundedDerivs (y k)).contDiff.continuous
    (Finset.prod_nonneg fun k _ => (hf.lower_pos (y k)).le)
    (Finset.prod_nonneg fun k _ => (hf.upper_pos (y k)).le)
    (glmProductLikelihood_mem_Icc hf.lower_pos hf.mem_Icc y) p

/-- The law of the overlap is a probability measure. -/
theorem isProbabilityMeasure_glmOverlapLaw (φ c d σ : ℝ) :
    IsProbabilityMeasure (glmOverlapLaw κ ι μ ν f φ c d σ) := by
  have := isProbabilityMeasure_glmJointLaw (κ := κ) (ι := ι) (μ := μ) hf.measurable_density
    (fun y s => (hf.lower_pos y).le.trans (hf.mem_Icc y s).1) hf.integral_eq_one φ c d σ
  rw [glmOverlapLaw_def]
  refine isProbabilityMeasure_bind (Measure.measurable_map_of_measurable_of_measurable_uncurry
    (hf.measurable_glmPosterior φ c d σ) measurable_overlap).aemeasurable (.of_forall fun z => ?_)
  have := hf.isProbabilityMeasure_glmPosterior (κ := κ) (ι := ι) hB z.2 (glmParam φ c d σ z.1.1)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

omit [SigmaFinite ν] in
/-- If the coordinates of the signal are bounded by `B`, then the overlap is bounded by `B ^ 2`. -/
theorem ae_abs_le_glmOverlapLaw (φ c d σ : ℝ) :
    ∀ᵐ x ∂glmOverlapLaw κ ι μ ν f φ c d σ, |x| ≤ B ^ 2 := by
  have (z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y)) :=
    hf.isProbabilityMeasure_glmPosterior (κ := κ) (ι := ι) hB z.2 (glmParam φ c d σ z.1.1)
  rw [glmOverlapLaw_def,
    Measure.ae_bind_map_iff (hf.measurable_glmPosterior φ c d σ) measurable_overlap
      (measurableSet_le (by fun_prop) (by fun_prop))]
  have h1 : ∀ᵐ z ∂glmJointLaw (κ := κ) (ι := ι) ν f μ φ c d σ, ∀ i, |z.1.2.1 i| ≤ B := by
    rw [glmJointLaw_def]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_forall_abs_eval_fst_le hB)))
  filter_upwards [h1] with z hz
  filter_upwards [(tilted_absolutelyContinuous _ _).ae_le (ae_forall_abs_eval_fst_le hB)] with ξ hξ
  have h := Finset.abs_sum_le_sum_abs (fun i => z.1.2.1 i * ξ.1 i) Finset.univ
  have h2 := h.trans (Finset.sum_le_card_nsmul _ _ (B * B) fun i _ =>
    abs_mul_le_mul_of_abs_le (hz i) (hξ i))
  rw [nsmul_eq_mul, Finset.card_univ, ← sq] at h2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)]
  exact inv_mul_le_of_le_mul₀ (by positivity) (sq_nonneg B) h2

/-- The moments of the overlap as means over the joint law of the model and the posterior law. -/
private theorem integral_pow_glmOverlapLaw (φ c d σ : ℝ) (k : ℕ) :
    ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c d σ = ((Fintype.card ι : ℝ)⁻¹) ^ k *
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), (∑ i, z.1.2.1 i * ξ.1 i) ^ k
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c d σ := by
  have := hf.isProbabilityMeasure_glmOverlapLaw (κ := κ) (ι := ι) hB φ c d σ
  rw [hf.integral_glmOverlapLaw (by fun_prop) (integrable_pow_of_ae_abs_le
    (hf.ae_abs_le_glmOverlapLaw hB φ c d σ) k)]
  simp only [mul_pow, integral_const_mul]

/-- **The moments of the overlap are nonnegative, and nondecreasing in the strength of the side
channel.** -/
theorem integral_pow_glmOverlapLaw_nonneg_and_mono (φ c σ : ℝ) {d e : ℝ} (hde : |d| ≤ e) (k : ℕ) :
    0 ≤ ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c d σ ∧
      ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c d σ ≤
        ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c e σ := by
  obtain ⟨h1, h2⟩ := integral_integral_tilted_glm_overlap_pow_nonneg_and_mono (κ := κ) (ι := ι)
    (hB.exists.elim fun x hx => (abs_nonneg x).trans hx) hB hf.measurable_density
    (fun y s => (hf.lower_pos y).trans_le (hf.mem_Icc y s).1) (fun y s => (hf.mem_Icc y s).2)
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
  have := hf.isProbabilityMeasure_glmOverlapLaw (κ := κ) (ι := ι) hB φ c d σ
  have hb := hf.ae_abs_le_glmOverlapLaw (κ := κ) (ι := ι) hB φ c d σ
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hi : Integrable (fun x => (x - glmMeanOverlap κ ι μ ν f φ c d σ) ^ 2)
      (glmOverlapLaw κ ι μ ν f φ c d σ) :=
    integrable_pow_of_ae_norm_le (by fun_prop) (hb.mono fun x hx =>
      (norm_sub_le _ _).trans (add_le_add_left hx _)) 2
  have hm := integral_glmOverlapIntegrand_eq_inv_card_mul (κ := κ) (ι := ι) hB
    hf.measurable_density (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos
    hf.mem_Icc hf.integrable_upper φ c d σ
  rw [hf.integral_id_glmOverlapLaw hB, hf.integral_glmOverlapLaw (by fun_prop) hi]
  simp only [glmOverlapVariance_def, glmMeanOverlap_def]
  rw [integral_sq_overlap_sub_mul_twoSampleDensity_eq hB hf.measurable_density
      (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos hf.mem_Icc
      hf.integrable_upper, hm]
  simp only [← mul_sub, mul_pow, integral_const_mul, inv_pow]

end IsRegularOutputChannel

end ProbabilityTheory
