/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneFamilySupInf
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyReferenceMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelInputLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelMeasurableChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannelLogBounded
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputFreeEntropyMixture
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The replica-symmetric formula for densities with an integrable envelope

The formula is proved in `GeneralizedLinearModelMeasurableChannel.lean` for densities that are at
most a constant with respect to a finite measure. Here the reference measure `ν` is `σ`-finite, and
the densities have an envelope `f y s ≤ M y`, where `M` and `M * log M` are integrable. With respect
to the finite measure `M ν` the densities are `f / M ≤ 1`. The free entropy per observation changes
by the mean of `log M`, in the finite model and in the formula. The two corrections agree in the
limit, because the input of an observation is asymptotically Gaussian.

An important case is a bounded function of the input with Gaussian noise.

## Main results

* `ProbabilityTheory.tendsto_glmFreeEntropy_sub_of_envelope`: the formula if the number of
  observations per coordinate is bounded.
* `ProbabilityTheory.tendsto_glmFreeEntropy_of_envelope`: the limit if this number converges.
* `ProbabilityTheory.tendsto_glmFreeEntropy_nonlinearKernel`: the observations `φ (s, a) + z` with a
  bounded measurable function `φ` and Gaussian noise `z`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Theorem 1. The hypotheses there are different, and the envelope is not in the paper.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℝ → ℝ} {M : Y → ℝ}

/-- **The free entropy for another reference measure.** The densities are `M y * g y s` with
`0 ≤ g ≤ 1`. With respect to the measure `M ν` they are `g`, and the free entropy changes by the
number of observations times the mean of `log M`. -/
private theorem glmFreeEntropy_eq_withDensity_add [SigmaFinite ν] (hMm : Measurable M)
    (hM0 : ∀ y, 0 ≤ M y) (hM : Integrable M ν) (hML : Integrable (fun y => M y * log (M y)) ν)
    (hgm : Measurable (Function.uncurry g)) (hg : ∀ y s, g y s ∈ Icc 0 1)
    (hg1 : ∀ s, ∫ y, M y * g y s ∂ν = 1) (μ : Measure ℝ) [IsProbabilityMeasure μ] (κ ι : Type*)
    [Fintype κ] [Fintype ι] :
    glmFreeEntropy κ ι μ ν (fun y s => M y * g y s) =
      glmFreeEntropy κ ι μ (ν.withDensity fun y => ENNReal.ofReal (M y)) g +
        Fintype.card κ * ∫ u : ι → ℝ, ∫ x : ι → ℝ,
          ∫ y, M y * g y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i) * log (M y) ∂ν
            ∂(Measure.pi fun _ => μ) ∂Measure.pi fun _ => gaussianReal 0 1 := by
  have hfin : IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (M y)) :=
    isFiniteMeasure_withDensity_ofReal hM.2
  have h1 (Φ : κ → ι → ℝ) := integral_pi_mixture_mul_log_eq_withDensity_add (κ := κ)
    (μ := Measure.pi fun _ : ι => μ) (ρ := fun _ => ν) (M := fun _ => M)
    (g := fun k y x => g y ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i)) (fun _ => hMm)
    (fun _ => hM0) (fun _ => hM) (fun _ => hML)
    (fun k => hgm.comp (f := fun p : Y × (ι → ℝ) =>
      (p.1, (√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * p.2 i)) (by fun_prop))
    (fun _ _ _ => hg _ _) fun _ _ => hg1 _
  obtain ⟨L, hL⟩ : ∃ L : (ι → ℝ) → ℝ, ∀ u, ∫ x : ι → ℝ,
      ∫ y, M y * g y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i) * log (M y) ∂ν
        ∂(Measure.pi fun _ => μ) = L u := ⟨_, fun _ => rfl⟩
  have hLb (u : ι → ℝ) : ‖L u‖ ≤ ∫ y, ‖M y * log (M y)‖ ∂ν := by
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => μ)
      (f := fun x : ι → ℝ =>
        ∫ y, M y * g y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i) * log (M y) ∂ν)
      (C := ∫ y, ‖M y * log (M y)‖ ∂ν) (.of_forall fun x =>
        norm_integral_le_of_norm_le hML.norm (.of_forall fun y => ?_))
    · rwa [probReal_univ, mul_one, hL] at h
    · rw [mul_right_comm, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((norm_of_nonneg (hg _ _).1).trans_le (hg _ _).2)
  have hLm : Measurable L := by
    rw [← funext hL]
    refine Measurable.integral_prod_right' (f := fun p : (ι → ℝ) × (ι → ℝ) =>
      ∫ y, M y * g y ((√(Fintype.card ι))⁻¹ * ∑ i, p.1 i * p.2 i) * log (M y) ∂ν) ?_
    refine Measurable.integral_prod_right' (f := fun q : ((ι → ℝ) × (ι → ℝ)) × Y =>
      M q.2 * g q.2 ((√(Fintype.card ι))⁻¹ * ∑ i, q.1.1 i * q.1.2 i) * log (M q.2)) ?_
    have h := hgm.comp (f := fun q : ((ι → ℝ) × (ι → ℝ)) × Y =>
      (q.2, (√(Fintype.card ι))⁻¹ * ∑ i, q.1.1 i * q.1.2 i)) (by fun_prop)
    exact ((hMm.comp measurable_snd).mul h).mul (hMm.comp measurable_snd).log
  have hLi : Integrable L (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    .of_bound hLm.aestronglyMeasurable _ (.of_forall hLb)
  have hk := measurePreserving_eval (fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
  have h2 (k : κ) : Integrable (fun Φ : κ → ι → ℝ => L (Φ k))
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) :=
    (hk k).integrable_comp_of_integrable hLi
  have h3 (k : κ) : ∫ Φ : κ → ι → ℝ, L (Φ k)
      ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) =
        ∫ u, L u ∂Measure.pi fun _ : ι => gaussianReal 0 1 :=
    (hk k).integral_comp_of_aestronglyMeasurable hLi.aestronglyMeasurable
  have h4 := integrable_integral_glmLikelihood_mul_log (κ := κ) (ι := ι) (μ := μ)
    (ν := ν.withDensity fun y => ENNReal.ofReal (M y)) hgm hg
  rw [glmFreeEntropy_def, glmFreeEntropy_def]
  simp only [glmLikelihood_def, Matrix.of_apply, h1, hL] at h4 ⊢
  rw [integral_add h4 (integrable_finsetSum _ fun k _ => h2 k),
    integral_finsetSum _ fun k _ => h2 k]
  simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The free entropy of the output channel for another reference measure. The correction does not
depend on the known part of the input. -/
private theorem outputFreeEntropy_eq_withDensity_add [SFinite ν] (hMm : Measurable M)
    (hM0 : ∀ y, 0 ≤ M y) (hM : Integrable M ν) (hML : Integrable (fun y => M y * log (M y)) ν)
    (hgm : Measurable (Function.uncurry g)) (hg : ∀ y s, g y s ∈ Icc 0 1) (d : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    outputFreeEntropy ν (fun y s => M y * g y s) (d ^ 2) (t * d ^ 2) =
      outputFreeEntropy (ν.withDensity fun y => ENNReal.ofReal (M y)) g (d ^ 2) (t * d ^ 2) +
        ∫ z, ∫ y, M y * g y (d * z) * log (M y) ∂ν ∂gaussianReal 0 1 := by
  have hfin : IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (M y)) :=
    isFiniteMeasure_withDensity_ofReal hM.2
  have hm : Measurable (Function.uncurry fun y s => M y * g y s) :=
    (hMm.comp measurable_fst).mul hgm
  have hgd := hgm.comp (f := fun q : (Y × ℝ) × ℝ =>
    (q.1.1, d * (√t * q.1.2 + √(1 - t) * q.2))) (by fun_prop)
  rw [outputFreeEntropy_eq_integral_prod hMm hM hML hm (fun y s => ⟨mul_nonneg (hM0 y) (hg y s).1,
      mul_le_of_le_one_right (hM0 y) (hg y s).2⟩) d ht,
    outputFreeEntropy_eq_integral_prod (M := fun _ => 1) measurable_const (integrable_const _)
      (integrable_const _) hgm hg d ht, prod_withDensity_left hMm.ennreal_ofReal]
  have h1 := integral_mixture_mul_log_eq_withDensity_add (ν := ν.prod (gaussianReal 0 1))
    (μ := gaussianReal 0 1) (M := fun p : Y × ℝ => M p.1)
    (g := fun p w => g p.1 (d * (√t * p.2 + √(1 - t) * w))) (fun _ => hM0 _) (hM.comp_fst _)
    (hML.comp_fst _) hgd fun _ _ => hg _ _
  refine h1.trans (congrArg _ ?_)
  refine integral_integral_prod_split_gaussianReal (ν := ν)
    (H := fun y z => M y * g y (d * z) * log (M y)) (B := fun y => |M y * log (M y)|) ?_ hML.abs
      (fun y z => ?_) ht
  · have h := hgm.comp (f := fun q : Y × ℝ => (q.1, d * q.2)) (by fun_prop)
    exact ((hMm.comp measurable_fst).mul h).mul (hMm.comp measurable_fst).log
  · rw [mul_right_comm, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg (hg _ _).1).trans_le (hg _ _).2)

/-- The free entropy of an output channel with densities in `[0, 1]` is bounded in the variance of
the known part of the input. -/
private theorem exists_forall_abs_outputFreeEntropy_le [IsFiniteMeasure ν]
    (hgm : Measurable (Function.uncurry g)) (hg : ∀ y s, g y s ∈ Icc 0 1)
    (hg1 : ∀ s, ∫ y, g y s ∂ν = 1) (d : ℝ) :
    ∃ W, ∀ t ∈ Icc (0 : ℝ) 1, |outputFreeEntropy ν g (d ^ 2) (t * d ^ 2)| ≤ W := by
  refine ⟨|outputFreeEntropy ν g 0 0| + (1 + √1 * (1 + log 1)) * √(ν.real univ) *
    √(∫ z, ∫ y, |g y (d * z) - g y (0 * z)| ∂ν ∂gaussianReal 0 1), fun t ht => ?_⟩
  have h := abs_outputFreeEntropy_sub_le_of_density le_rfl hgm hgm hg hg hg1 hg1 d 0 ht
  rw [zero_pow two_ne_zero, mul_zero] at h
  linarith [abs_sub_abs_le_abs_sub (outputFreeEntropy ν g (d ^ 2) (t * d ^ 2))
    (outputFreeEntropy ν g 0 0)]

/-- The replica-symmetric formula for another reference measure. -/
private theorem glmRSFreeEntropy_eq_withDensity_add [SFinite ν] (hMm : Measurable M)
    (hM0 : ∀ y, 0 ≤ M y) (hM : Integrable M ν) (hML : Integrable (fun y => M y * log (M y)) ν)
    (hgm : Measurable (Function.uncurry g)) (hg : ∀ y s, g y s ∈ Icc 0 1)
    (hg1 : ∀ s, ∫ y, M y * g y s ∂ν = 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x => x ^ 2) μ) {a : ℝ} (ha : 0 ≤ a) :
    glmRSFreeEntropy μ ν (fun y s => M y * g y s) a =
      glmRSFreeEntropy μ (ν.withDensity fun y => ENNReal.ofReal (M y)) g a +
        a * ∫ z, ∫ y, M y * g y (√(∫ x, x ^ 2 ∂μ) * z) * log (M y) ∂ν ∂gaussianReal 0 1 := by
  have hfin : IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (M y)) :=
    isFiniteMeasure_withDensity_ofReal hM.2
  have hg1' (s : ℝ) : ∫ y, g y s ∂(ν.withDensity fun y => ENNReal.ofReal (M y)) = 1 := by
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hM.aemeasurable (.of_forall hM0)]
    exact hg1 s
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hq {q : ℝ} (h : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ)) :
      ∃ t ∈ Icc (0 : ℝ) 1, q = t * √(∫ x, x ^ 2 ∂μ) ^ 2 := by
    rw [sq_sqrt hρ]
    rcases hρ.eq_or_lt with h0 | h0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [zero_mul]
      exact le_antisymm (h.2.trans_eq h0.symm) h.1
    · exact ⟨_, ⟨div_nonneg h.1 hρ, div_le_one_of_le₀ h.2 hρ⟩, (div_mul_cancel₀ q h0.ne').symm⟩
  obtain ⟨W, hW⟩ := exists_forall_abs_outputFreeEntropy_le hgm hg hg1' √(∫ x, x ^ 2 ∂μ)
  have hW' (q : Icc 0 (∫ x, x ^ 2 ∂μ)) : |a * outputFreeEntropy
      (ν.withDensity fun y => ENNReal.ofReal (M y)) g (∫ x, x ^ 2 ∂μ) q| ≤ a * W := by
    obtain ⟨t, ht, h⟩ := hq q.property
    rw [abs_mul, abs_of_nonneg ha, h]
    nth_rw 1 [← sq_sqrt hρ]
    exact mul_le_mul_of_nonneg_left (hW t ht) ha
  have hadd (q : Icc 0 (∫ x, x ^ 2 ∂μ)) :
      outputFreeEntropy ν (fun y s => M y * g y s) (∫ x, x ^ 2 ∂μ) q =
        outputFreeEntropy (ν.withDensity fun y => ENNReal.ofReal (M y)) g (∫ x, x ^ 2 ∂μ) q +
          ∫ z, ∫ y, M y * g y (√(∫ x, x ^ 2 ∂μ) * z) * log (M y) ∂ν ∂gaussianReal 0 1 := by
    obtain ⟨t, ht, h⟩ := hq q.property
    have h' := outputFreeEntropy_eq_withDensity_add hMm hM0 hM hML hgm hg √(∫ x, x ^ 2 ∂μ) ht
    rwa [← h, sq_sqrt hρ] at h'
  have hne : Nonempty (Icc 0 (∫ x, x ^ 2 ∂μ)) := ⟨⟨0, le_rfl, hρ⟩⟩
  have hbelow (r : Ici (0 : ℝ)) : BddBelow (range fun q : Icc 0 (∫ x, x ^ 2 ∂μ) =>
      a * outputFreeEntropy (ν.withDensity fun y => ENNReal.ofReal (M y)) g (∫ x, x ^ 2 ∂μ) q +
        scalarChannelFreeEntropy μ r - 1 / 2 * r * q) := by
    refine ⟨-(a * W) + scalarChannelFreeEntropy μ r - 1 / 2 * r * ∫ x, x ^ 2 ∂μ,
      forall_mem_range.2 fun q => ?_⟩
    linarith [(abs_le.1 (hW' q)).1,
      mul_le_mul_of_nonneg_left q.property.2 (mul_nonneg one_half_pos.le r.property)]
  rw [glmRSFreeEntropy_def, glmRSFreeEntropy_def, ← ciSup_ciInf_add_const hbelow]
  · refine iSup_congr fun r => iInf_congr fun q => ?_
    rw [hadd]
    ring
  · -- the overlap of the scalar channel bounds the infimum
    refine ⟨a * W + scalarChannelFreeEntropy μ 0, forall_mem_range.2 fun r => ?_⟩
    obtain ⟨q, hqr⟩ : ∃ q : Icc 0 (∫ x, x ^ 2 ∂μ), (q : ℝ) = scalarChannelOverlap μ r :=
      ⟨⟨_, scalarChannelOverlap_nonneg μ r, scalarChannelOverlap_le h2 r.property⟩, rfl⟩
    refine (ciInf_le (hbelow r) q).trans ?_
    have h := scalarChannelFreeEntropy_add_mul_sub_le h2 r.property (le_refl (0 : ℝ))
    rw [← hqr] at h
    linarith [(abs_le.1 (hW' q)).2]

/-- **The replica-symmetric formula for densities with an integrable envelope.** Let `f · s` be
probability densities with respect to a `σ`-finite measure `ν`, which are jointly measurable, with
`f y s ≤ M y`. Let `M` and `M * log M` be integrable, and let the second moment of the prior `μ` be
finite. If the number of coordinates of the signal tends to infinity and the number of observations
per coordinate minus `α i ∈ [0, A]` tends to zero, then the difference between the free entropy per
coordinate and the replica-symmetric formula for `α i` tends to zero. -/
theorem tendsto_glmFreeEntropy_sub_of_envelope [SigmaFinite ν] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {A : ℝ} {α : T → ℝ} (hMm : Measurable M)
    (hM : Integrable M ν) (hML : Integrable (fun y => M y * log (M y)) ν)
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, f y s ∈ Icc 0 (M y))
    (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) (h2 : Integrable (fun x => x ^ 2) μ)
    (hα : ∀ᶠ i in l, α i ∈ Icc 0 A)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmFreeEntropy (κ i) (ι i) μ ν f -
      glmRSFreeEntropy μ ν f (α i)) l (𝓝 0) := by
  have hM0 (y : Y) : 0 ≤ M y := (hf y 0).1.trans (hf y 0).2
  obtain ⟨g, hg⟩ : ∃ g : Y → ℝ → ℝ, ∀ y s, g y s = f y s / M y := ⟨_, fun _ _ => rfl⟩
  have hgf : f = fun y s => M y * g y s := by
    funext y s
    rw [hg, mul_div_cancel_of_imp' fun h0 => le_antisymm ((hf y s).2.trans_eq h0) (hf y s).1]
  have hgm : Measurable (Function.uncurry g) := by
    simp only [funext₂ hg]
    exact hfm.div (hMm.comp measurable_fst)
  have hg01 (y : Y) (s : ℝ) : g y s ∈ Icc 0 1 := by
    rw [hg]
    exact ⟨div_nonneg (hf y s).1 (hM0 y), div_le_one_of_le₀ (hf y s).2 (hM0 y)⟩
  subst hgf
  have hfin : IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (M y)) :=
    isFiniteMeasure_withDensity_ofReal hM.2
  have h3 := tendsto_glmFreeEntropy_sub_of_measurable (κ := κ) (ι := ι) (K := 1)
    (ν := ν.withDensity fun y => ENNReal.ofReal (M y)) hgm hg01 (fun s => by
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hM.aemeasurable (.of_forall hM0)]
      exact hf1 s) h2 hα hlim hcard
  -- the mean of `log M` for the input `s`
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ s, ∫ y, M y * g y s * log (M y) ∂ν = F s :=
    ⟨_, fun _ => rfl⟩
  have hFm : Measurable F := by
    rw [← funext hF]
    exact ((hfm.comp measurable_swap).mul
      (hMm.comp measurable_snd).log).integral_prod_right'
  have hFb (s : ℝ) : |F s| ≤ ∫ y, ‖M y * log (M y)‖ ∂ν := by
    rw [← hF, ← norm_eq_abs]
    refine norm_integral_le_of_norm_le hML.norm (.of_forall fun y => ?_)
    rw [mul_right_comm, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((norm_of_nonneg (hg01 _ _).1).trans_le (hg01 _ _).2)
  have h4 := tendsto_integral_comp_sum_mul_gaussianReal (ι := ι) h2 hFm hFb hcard
  have h5 : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) *
      (∫ u : ι i → ℝ, ∫ x : ι i → ℝ, F ((√(Fintype.card (ι i)))⁻¹ * ∑ j, u j * x j)
        ∂(Measure.pi fun _ => μ) ∂Measure.pi fun _ => gaussianReal 0 1) -
        α i * ∫ z, F (√(∫ x, x ^ 2 ∂μ) * z) ∂gaussianReal 0 1) l (𝓝 0) := by
    have h6 := (bdd_le_mul_tendsto_zero' A (hα.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
      (tendsto_sub_nhds_zero_iff.2 h4)).add (hlim.mul h4)
    rw [zero_mul, add_zero] at h6
    exact h6.congr fun i => by ring
  have h7 := h3.add h5
  rw [add_zero] at h7
  refine h7.congr' ?_
  filter_upwards [hα] with i hi
  rw [glmFreeEntropy_eq_withDensity_add hMm hM0 hM hML hgm hg01 hf1,
    glmRSFreeEntropy_eq_withDensity_add hMm hM0 hM hML hgm hg01 hf1 h2 hi.1]
  simp only [hF]
  ring

/-- **The limit of the free entropy for densities with an integrable envelope**, if the number of
observations per coordinate of the signal tends to `a`. The hypotheses are those of
`ProbabilityTheory.tendsto_glmFreeEntropy_sub_of_envelope`. -/
theorem tendsto_glmFreeEntropy_of_envelope [SigmaFinite ν] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] (hMm : Measurable M)
    (hM : Integrable M ν) (hML : Integrable (fun y => M y * log (M y)) ν)
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, f y s ∈ Icc 0 (M y))
    (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) (h2 : Integrable (fun x => x ^ 2) μ) {a : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmFreeEntropy (κ i) (ι i) μ ν f) l
      (𝓝 (glmRSFreeEntropy μ ν f a)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have ha : 0 ≤ a := ge_of_tendsto' hlim fun i => by positivity
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_glmFreeEntropy_sub_of_envelope (A := a)
    (α := fun _ => a) hMm hM hML hfm hf hf1 h2 (.of_forall fun _ => ⟨ha, le_rfl⟩)
    (tendsto_sub_nhds_zero_iff.2 hlim) hcard)

/-- **The replica-symmetric formula for a nonlinear output with Gaussian noise.** The observations
are `φ (s, a) + z`, where `s` is the normalized product of a row of the design with the signal, the
variable `a` has the law `P`, and `z` is standard Gaussian. The function `φ` is bounded and
measurable, and the prior has a finite second moment. For example, `φ` can be the sign of `s`. -/
theorem tendsto_glmFreeEntropy_nonlinearKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → Ω → ℝ} {B : ℝ}
    (hφ : Measurable (Function.uncurry φ)) (hB : ∀ s a, |φ s a| ≤ B) {T : Type*} {l : Filter T}
    {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (h2 : Integrable (fun x => x ^ 2) μ) {α : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ (gaussianReal 0 1) (nonlinearKernel P φ)) l
        (𝓝 (glmRSFreeEntropy μ (gaussianReal 0 1) (nonlinearKernel P φ) α)) := by
  have h3 (c : ℝ) : Integrable (fun y => exp (c * |y|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_gaussianReal c
  refine tendsto_glmFreeEntropy_of_envelope (M := fun y => exp (B * |y|)) (by fun_prop) (h3 B) ?_
    (measurable_nonlinearKernel hφ) (fun y s => ?_) (integral_nonlinearKernel hφ hB) h2 hlim hcard
  · simp only [log_exp]
    refine (h3 (2 * |B|)).mono' (by fun_prop) (.of_forall fun y => ?_)
    have h4 : |B * (|y|)| ≤ |B| * |y| := by rw [abs_mul, abs_abs]
    rw [norm_mul, norm_of_nonneg (exp_pos _).le, two_mul, add_mul, exp_add]
    exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans h4))
      (h4.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
      (norm_nonneg _) (exp_pos _).le
  · have h := nonlinearKernel_mem_Icc (P := P) hφ hB y s
    exact ⟨(exp_pos _).le.trans h.1, h.2⟩

end ProbabilityTheory
