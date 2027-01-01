/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyProductDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The end values of the interpolation for generalized linear models

The interpolating model has a design of variance `φ ^ 2`, a known noise of variance `c ^ 2`, a
hidden noise of variance `σ ^ 2`, and a side channel of strength `d ^ 2`. This file computes its
free entropy in two cases. For `φ = 1 / √n` and no noise and no side channel it is the free entropy
of the original model. For `φ = 0` the partition function is a product, and the free entropy is a
sum of the free entropies of scalar channels.

## Main results

* `ProbabilityTheory.integral_integral_mul_log_glm_design`: the original model.
* `ProbabilityTheory.glmPartition_glmParam_zero`: the partition function without a design.
* `ProbabilityTheory.integral_integral_mul_log_glm_zero`: the free entropy without a design.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4.1, Lemma 1 and Eq. (102).
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ ι Y : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Y]

/-- The parts of the observations and of the standard Gaussian variables that matter without a
design: pairs of an observation and the known part of its noise, and the side channel. -/
theorem measurePreserving_observation_noise_side (ν : Measure Y) [SigmaFinite ν] (ω : Measure ℝ)
    [IsProbabilityMeasure ω] :
    MeasurePreserving (fun z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
        (fun k => (z.1 k, z.2 (.inr (.inl k))), fun i => z.2 (.inr (.inr i))))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ω))
      ((Measure.pi fun _ => ν.prod ω).prod (Measure.pi fun _ => ω)) := by
  have h1 := measurePreserving_sumPiEquivProdPi (ι := κ × ι) (ι' := κ ⊕ ι) fun _ => ω
  have h2 := measurePreserving_sumPiEquivProdPi (ι := κ) (ι' := ι) fun _ => ω
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : κ => ν)).prod
    (h2.comp (measurePreserving_snd.comp h1))
  have h4 := (measurePreserving_arrowProdEquivProdArrow Y ℝ κ (fun _ => ν) fun _ => ω).symm
  exact ((h4.prod (.id _)).comp (measurePreserving_prodAssoc _ _ _).symm).comp h3

omit [MeasurableSpace Y] in
/-- **Without a design the partition function is a product**, with one factor for each observation
and one factor for each coordinate of the side channel. -/
theorem glmPartition_glmParam_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : Y → ℝ → ℝ)
    (y : κ → Y) (c d σ : ℝ) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) :
    glmPartition μ (glmProductLikelihood f y) (glmParam 0 c d σ g) =
      (∏ k, ∫ w, f (y k) (c * g (.inr (.inl k)) + σ * w) ∂gaussianReal 0 1) *
        ∏ i, ∫ x, exp (d * x * g (.inr (.inr i)) - d ^ 2 * x ^ 2 / 2) ∂μ := by
  simp only [glmPartition_def, glmProductLikelihood_def, glmStatistic_apply, glmParam_def]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  have h (x : ι → ℝ) : exp (∑ i, d * g (.inr (.inr i)) * x i - d ^ 2 * (∑ i, x i ^ 2) / 2) =
      ∏ i, exp (d * x i * g (.inr (.inr i)) - d ^ 2 * x i ^ 2 / 2) := by
    rw [← exp_sum, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    simp only [mul_right_comm]
  simp only [h, mul_comm (∏ _, f _ _)]
  rw [integral_prod_mul (fun x : ι → ℝ => ∏ i, exp (d * x i * g (.inr (.inr i)) -
    d ^ 2 * x i ^ 2 / 2)) fun w : κ → ℝ => ∏ k, f (y k) (c * g (.inr (.inl k)) + σ * w k),
    mul_comm]
  rw [integral_fintype_prod_eq_prod fun k w => f (y k) (c * g (.inr (.inl k)) + σ * w),
    integral_fintype_prod_eq_prod fun i x => exp (d * x * g (.inr (.inr i)) - d ^ 2 * x ^ 2 / 2)]

variable {ν : Measure Y} {f : Y → ℝ → ℝ} {m M : Y → ℝ}

/-- The density of an observation given the known part of its input has the mean one, and the
integral of its entropy converges absolutely. -/
theorem integral_output_density_eq_one_and_integrable [SigmaFinite ν]
    (hfm : Measurable (Function.uncurry f)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hMi : Integrable M ν)
    (hi : Integrable (fun y => M y * (|log (m y)| + |log (M y)|)) ν) (c σ : ℝ) :
    ∫ z : Y × ℝ, ∫ w, f z.1 (c * z.2 + σ * w) ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) = 1 ∧
    Integrable (fun z : Y × ℝ => (∫ w, f z.1 (c * z.2 + σ * w) ∂gaussianReal 0 1) *
      log (∫ w, f z.1 (c * z.2 + σ * w) ∂gaussianReal 0 1)) (ν.prod (gaussianReal 0 1)) := by
  have hj : Measurable fun q : (Y × ℝ) × ℝ => f q.1.1 (c * q.1.2 + σ * q.2) :=
    hfm.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, c * q.1.2 + σ * q.2)) (by fun_prop)
  have hu := (StronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)
    hj.stronglyMeasurable).measurable
  have hb (z : Y × ℝ) (w : ℝ) := hf z.1 (c * z.2 + σ * w)
  have hn (z : Y × ℝ) (w : ℝ) : 0 ≤ f z.1 (c * z.2 + σ * w) := (hm _).le.trans (hb z w).1
  have hmem (z : Y × ℝ) : ∫ w, f z.1 (c * z.2 + σ * w) ∂gaussianReal 0 1 ∈
      Icc (m z.1) (M z.1) := by
    have h : Measurable fun w => f z.1 (c * z.2 + σ * w) := hj.comp measurable_prodMk_left
    exact (convex_Icc _ _).integral_mem isClosed_Icc (.of_forall (hb z))
      (.of_mem_Icc _ _ h.aemeasurable (.of_forall (hb z)))
  refine ⟨?_, ?_⟩
  · have hJ : Integrable (fun q : (Y × ℝ) × ℝ => f q.1.1 (c * q.1.2 + σ * q.2))
        ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) :=
      ((hMi.comp_fst _).comp_fst _).mono' hj.aestronglyMeasurable (.of_forall fun q =>
        (norm_of_nonneg (hn q.1 q.2)).trans_le (hb q.1 q.2).2)
    rw [integral_integral_swap (f := fun (z : Y × ℝ) w => f z.1 (c * z.2 + σ * w)) hJ]
    have h (w : ℝ) (hw : Integrable (fun z : Y × ℝ => f z.1 (c * z.2 + σ * w))
        (ν.prod (gaussianReal 0 1))) :
        ∫ z : Y × ℝ, f z.1 (c * z.2 + σ * w) ∂ν.prod (gaussianReal 0 1) = 1 := by
      rw [integral_prod_symm _ hw]
      simp [h1]
    rw [integral_congr_ae (hJ.prod_left_ae.mono h)]
    simp
  · refine (hi.comp_fst _).mono' (hu.mul hu.log).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, norm_of_nonneg ((hm _).le.trans (hmem z).1)]
    exact mul_le_mul (hmem z).2 (abs_log_le_of_mem_Icc (hm _) (hmem z)) (norm_nonneg _)
      ((hm _).le.trans ((hf z.1 0).1.trans (hf z.1 0).2))

/-- **The free entropy without a design** is the sum of the free entropies of the output channel for
each observation and of the scalar Gaussian channel for each coordinate of the signal. -/
theorem integral_integral_mul_log_glm_zero [SigmaFinite ν] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hMi : Integrable M ν)
    (hi : Integrable (fun y => M y * (|log (m y)| + |log (M y)|)) ν) {c d σ : ℝ} (hd : 0 ≤ d) :
    ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
      glmPartition μ (glmProductLikelihood f y) (glmParam 0 c d σ g) *
        log (glmPartition μ (glmProductLikelihood f y) (glmParam 0 c d σ g))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi (fun _ => ν) =
      Fintype.card κ * outputFreeEntropy ν f (c ^ 2 + σ ^ 2) (c ^ 2) +
        Fintype.card ι * scalarChannelFreeEntropy μ (d ^ 2) := by
  have hu := integral_output_density_eq_one_and_integrable hfm hm hf h1 hMi hi c σ
  have hv := integrable_scalarChannelZ_mul_log hB (sq_nonneg d)
  have hv1 : ∫ y, Z[μ, d ^ 2, y] ∂gaussianReal 0 1 = 1 := by
    simpa using (integral_prod_comp_add_eq_integral hB (sq_nonneg d) (φ := fun _ => 1)
      (g := fun _ => 1) continuous_const continuous_const (C := 1) (c := 0) (by simp)).symm
  have hψ := scalarChannelFreeEntropy_eq_integral hB (sq_nonneg d)
  simp only [sqrt_sq hd] at hv hv1 hψ
  have hT := measurePreserving_observation_noise_side (κ := κ) (ι := ι) ν (gaussianReal 0 1)
  have hP := integrable_and_integral_pi_mul_log (ι := κ) (μ := fun _ => ν.prod (gaussianReal 0 1))
    (fun _ => hu.1) fun _ => hu.2
  have hQ := integrable_and_integral_pi_mul_log (ι := ι) (μ := fun _ => gaussianReal 0 1)
    (fun _ => hv1) fun _ => hv
  have hR := integrable_and_integral_prod_mul_log
    (integral_pi_prod_eq_one fun _ => hu.1) (integral_pi_prod_eq_one fun _ => hv1) hP.1 hQ.1
  have hI := hT.integrable_comp_of_integrable hR.1
  have hS := (hT.integral_comp_of_aestronglyMeasurable hR.1.aestronglyMeasurable).trans hR.2
  simp only [Function.comp_def] at hI hS
  simp only [glmPartition_glmParam_zero]
  refine (integral_prod _ hI).symm.trans (hS.trans ?_)
  rw [hP.2, hQ.2, outputFreeEntropy_add_sq fun y => hfm.of_uncurry_left]
  rw [hψ, integral_prod _ hu.2]
  simp

/-- **The free entropy of the original model** is the value of the interpolating model without
side channel, without known and hidden noise and with the variance `1 / n` of the design. -/
theorem integral_integral_mul_log_glm_design [SigmaFinite ν] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {B : ℝ} (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f))
    (hfc : ∀ y, Continuous (f y)) (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y))
    (hi : Integrable (fun y => M y * (1 + |log (m y)| + |log (M y)|)) ν) :
    ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
      glmPartition μ (glmProductLikelihood f y) (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 g) *
        log (glmPartition μ (glmProductLikelihood f y) (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 g))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi (fun _ => ν) =
      glmFreeEntropy κ ι μ ν f := by
  have hZ (y : κ → Y) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) :
      glmPartition μ (glmProductLikelihood f y) (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 g) =
        glmLikelihood μ f (.of fun k i => g (.inl (k, i))) y := by
    simp only [glmPartition_def, glmProductLikelihood_def, glmStatistic_apply, glmParam_def,
      glmLikelihood_def]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      Finset.sum_const_zero, exp_zero, mul_one, mul_assoc, ← Finset.mul_sum]
    exact (integral_fun_fst (μ := Measure.pi fun _ : ι => μ)
      (ν := Measure.pi fun _ : κ => gaussianReal 0 1) fun x : ι → ℝ =>
        ∏ k, f (y k) ((√(Fintype.card ι))⁻¹ * ∑ i, g (.inl (k, i)) * x i)).trans (by simp)
  have hI := integrable_mul_log_glm_product (κ := κ) (ι := ι) hB hfm hfc hm hf hi
    (√(Fintype.card ι))⁻¹ 0 0 0
  have hL : Measurable fun p : (κ → ι → ℝ) × (κ → Y) => glmLikelihood μ f (.of p.1) p.2 := by
    have h (k : κ) : Measurable fun q : ((κ → ι → ℝ) × (κ → Y)) × (ι → ℝ) =>
        f (q.1.2 k) ((√(Fintype.card ι))⁻¹ * ∑ i, q.1.1 k i * q.2 i) :=
      hfm.comp (f := fun q : ((κ → ι → ℝ) × (κ → Y)) × (ι → ℝ) =>
        (q.1.2 k, (√(Fintype.card ι))⁻¹ * ∑ i, q.1.1 k i * q.2 i)) (by fun_prop)
    exact (StronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : ι => μ)
      (Finset.measurable_prod _ fun k _ => h k).stronglyMeasurable).measurable
  have hT := (TauCeti.measurePreserving_curry fun (_ : κ) (_ : ι) => gaussianReal 0 1).comp
    (measurePreserving_fst.comp
      (measurePreserving_sumPiEquivProdPi (ι := κ × ι) (ι' := κ ⊕ ι) fun _ => gaussianReal 0 1))
  rw [integral_integral_swap (f := fun (y : κ → Y) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) =>
    glmPartition μ (glmProductLikelihood f y) (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 g) *
      log (glmPartition μ (glmProductLikelihood f y) (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 g))) hI]
  simp only [hZ, glmFreeEntropy_def]
  exact hT.integral_comp_of_aestronglyMeasurable
    (g := fun Φ : κ → ι → ℝ => ∫ y, glmLikelihood μ f (.of Φ) y * log (glmLikelihood μ f (.of Φ) y)
      ∂(Measure.pi fun _ : κ => ν))
    (hL.mul hL.log).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

end ProbabilityTheory
