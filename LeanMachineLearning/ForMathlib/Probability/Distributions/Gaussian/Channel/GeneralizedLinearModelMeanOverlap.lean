/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelUniformBounds
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelFreeEntropyVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelTwoSamples
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The limit of the mean overlap in a generalized linear model

A signal with bounded independent coordinates is observed through a Gaussian design and a regular
output channel, and every coordinate is also observed through a scalar Gaussian channel with the
signal-to-noise ratio `γ`. Half of the mean overlap of the signal and a sample of its posterior law
is the slope at `γ` of a supporting line of the free entropy per coordinate. The free entropy
converges to the replica-symmetric formula, and the derivative of the formula is half the optimal
overlap. So the mean overlap converges to the optimal overlap.

## Main results

* `ProbabilityTheory.integral_log_glmPartition_eq_glmSideFreeEntropy`: the free entropy is the mean
  log-partition function under the joint law of the model.
* `ProbabilityTheory.IsRegularOutputChannel.glmSideFreeEntropy_add_mul_sub_le`: the supporting line.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_integral_glmOverlapIntegrand`: the limit for
  `γ > 0`, where the formula is differentiable.
* `ProbabilityTheory.IsRegularOutputChannel.eventually_integral_glmOverlapIntegrand_lt`: the upper
  bound for `γ ≥ 0`, if the optimal overlap is unique.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 5.3.1.
-/

public section

open Filter MeasureTheory Real Set TauCeti TauCeti.MeasureTheory
open scoped Topology

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The free entropy is the mean log-partition function** under the joint law of the model, if the
log-partition function is integrable. -/
theorem integral_log_glmPartition_eq_glmSideFreeEntropy {κ ι : Type*} [Fintype κ] [Fintype ι]
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 ≤ f y s) (φ c d σ : ℝ)
    (hi : Integrable (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1)))
      (glmJointLaw ν f μ φ c d σ)) :
    ∫ z, log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1))
      ∂glmJointLaw (κ := κ) (ι := ι) ν f μ φ c d σ = glmSideFreeEntropy κ ι μ ν f φ c d σ := by
  have hT := measurePreserving_glmJointLaw (κ := κ) (ι := ι) (ν := ν) (μ := μ) hfm φ c d σ
  have hm : Measurable fun z : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
      glmProductLikelihood f z.1.1 (glmStatistic z.2.1 z.2.2 (glmParam φ c d σ z.1.2)) := by
    have h := measurable_glmProductLikelihood (κ := κ) hfm
    fun_prop
  have h0 (z : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × ((ι → ℝ) × (κ → ℝ))) :
      0 ≤ glmProductLikelihood f z.1.1 (glmStatistic z.2.1 z.2.2 (glmParam φ c d σ z.1.2)) := by
    rw [glmProductLikelihood_def]
    exact mul_nonneg (Finset.prod_nonneg fun k _ => hf _ _) (exp_pos _).le
  have hi' := hT.integrable_comp_of_integrable hi
  rw [integrable_withDensity_ofReal_iff hm.aemeasurable (.of_forall h0)] at hi'
  rw [← hT.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable,
    integral_withDensity_ofReal hm.aemeasurable (.of_forall h0), glmSideFreeEntropy_def]
  simp only [Function.comp_def, smul_eq_mul] at hi' ⊢
  rw [integral_prod _ hi', integral_prod _ hi'.integral_prod_left]
  simp only [integral_mul_const, ← glmPartition_def]

namespace IsRegularOutputChannel

variable {C m M : Y → ℝ} {B : ℝ} (hf : IsRegularOutputChannel ν f C m M) (hB : ∀ᵐ x ∂μ, |x| ≤ B)
include hf hB

/-- **Half of the mean overlap is the slope of a supporting line of the free entropy per
coordinate**, as a function of the signal-to-noise ratio of the side channel. -/
theorem glmSideFreeEntropy_add_mul_sub_le (κ ι : Type*) [Fintype κ] [Fintype ι] [Nonempty ι]
    (φ c σ : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f φ c √t σ +
        (∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
          glmOverlapIntegrand μ (glmProductLikelihood f y) (glmParam φ c √t σ g)
            ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν) / 2 * (s - t) ≤
      (Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f φ c √s σ := by
  have hf0 (y : Y) (s : ℝ) : 0 < f y s := (hf.lower_pos y).trans_le (hf.mem_Icc y s).1
  have hi (d : ℝ) : Integrable
      (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
        log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1)))
      (glmJointLaw ν f μ φ c d σ) := by
    have := isProbabilityMeasure_glmJointLaw (κ := κ) (ι := ι) (μ := μ) hf.measurable_density
      (fun y s => (hf0 y s).le) hf.integral_eq_one φ c d σ
    exact (memLp_and_variance_log_glmPartition_le hB hf.measurable_density hf.measurable_lower
      hf.measurable_upper hf.hasLogBoundedDerivs hf.lower_pos hf.mem_Icc hf.integral_eq_one
      hf.integrable_mul_sq_log hf.integrable_mul_log hf.integrable_derivBound_mul φ c d
      σ).1.integrable one_le_two
  have h := integral_log_glmPartition_add_mul_sub_le
    (hB.exists.elim fun x hx => (abs_nonneg x).trans hx) hB hf.measurable_density hf0
    (fun y s => (hf.mem_Icc y s).2) hf.integral_eq_one φ c σ (hi 0) ht hs
  simp only [integral_log_glmPartition_eq_glmSideFreeEntropy hf.measurable_density
    (fun y s => (hf0 y s).le) φ c _ σ (hi _)] at h
  rw [integral_glmOverlapIntegrand_eq_inv_card_mul hB hf.measurable_density
    (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos hf.mem_Icc
    hf.integrable_upper]
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card ι)))
  linarith

variable {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)]
  [∀ i, Nonempty (ι i)] {α γ q : ℝ}

/-- **The limit of the mean overlap.** The number of coordinates of the signal tends to infinity,
and the number of observations per coordinate tends to `α`. If the replica-symmetric formula is
differentiable at the signal-to-noise ratio `γ > 0` of the side channel, then the mean overlap of
the signal and a sample of its posterior law tends to the optimal overlap `q`. All but countably
many `γ` satisfy this condition. -/
theorem tendsto_integral_glmOverlapIntegrand (hγ : 0 < γ)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop)
    (hq : IsOptimalGLMOverlap μ ν f α γ q)
    (hdiff : DifferentiableAt ℝ (glmSideRSFreeEntropy μ ν f α) γ) :
    Tendsto (fun i => ∫ y : κ i → Y, ∫ g : (κ i × ι i) ⊕ κ i ⊕ ι i → ℝ,
      glmOverlapIntegrand μ (glmProductLikelihood f y)
        (glmParam (√(Fintype.card (ι i)))⁻¹ 0 √γ 0 g)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν) l (𝓝 q) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hlim fun i => by positivity
  have h := (tendsto_deriv_of_forall_add_mul_sub_le (Ici_mem_nhds hγ)
    (fun y hy => .of_forall fun i => hf.glmSideFreeEntropy_add_mul_sub_le hB (κ i) (ι i)
      (√(Fintype.card (ι i)))⁻¹ 0 0 hγ.le hy)
    (fun y hy => hf.tendsto_glmSideFreeEntropy hB hy hlim hcard) hdiff).mul_const 2
  rw [hf.deriv_glmSideRSFreeEntropy (integrable_pow_of_ae_abs_le hB 2) hα hγ hq hdiff] at h
  simpa only [div_mul_cancel₀ _ (two_ne_zero' ℝ)] using h

/-- **An upper bound for the mean overlap.** The number of coordinates of the signal tends to
infinity, and the number of observations per coordinate tends to `α`. Let `q` be the unique optimal
overlap at the signal-to-noise ratio `γ ≥ 0` of the side channel. Then the mean overlap is
eventually smaller than every `b > q`. The case `γ = 0` is the model without a side channel. -/
theorem eventually_integral_glmOverlapIntegrand_lt (hγ : 0 ≤ γ)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop)
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α γ p → p = q) {b : ℝ} (hb : q < b) :
    ∀ᶠ i in l, ∫ y : κ i → Y, ∫ g : (κ i × ι i) ⊕ κ i ⊕ ι i → ℝ,
      glmOverlapIntegrand μ (glmProductLikelihood f y)
        (glmParam (√(Fintype.card (ι i)))⁻¹ 0 √γ 0 g)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂(Measure.pi fun _ => ν) < b := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hα : 0 ≤ α := ge_of_tendsto' hlim fun i => by positivity
  have hd := (hf.hasDerivWithinAt_glmSideRSFreeEntropy (integrable_pow_of_ae_abs_le hB 2) hα hγ
    hq).mono (Ici_subset_Ici.2 hγ)
  refine (eventually_lt_of_forall_add_mul_sub_le self_mem_nhdsWithin
    (fun y (hy : γ ≤ y) => .of_forall fun i => hf.glmSideFreeEntropy_add_mul_sub_le hB (κ i) (ι i)
      (√(Fintype.card (ι i)))⁻¹ 0 0 hγ (hγ.trans hy))
    (fun y hy => hf.tendsto_glmSideFreeEntropy hB (hγ.trans hy) hlim hcard) hd
    (div_lt_div_of_pos_right hb two_pos)).mono fun i hi => ?_
  exact (div_lt_div_iff_of_pos_right two_pos).1 hi

end IsRegularOutputChannel

end ProbabilityTheory
