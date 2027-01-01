/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapTerm
public import LeanMachineLearning.ForMathlib.Probability.Bayes.TwoSampleDensity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelReplica
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelObservations
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Two samples of the posterior law of a generalized linear model

Under the joint law of an interpolating generalized linear model, the hidden variables and one
sample of their posterior law have the same joint law as two samples of the posterior law. This is
the Nishimori identity. Here it is stated with the density `ProbabilityTheory.twoSampleDensity`.
It connects the two forms in which the overlap occurs: the concentration of the overlap is proved
under the joint law, and the derivative of the free entropy contains two samples of the posterior
law.

## Main results

* `ProbabilityTheory.integral_integral_tilted_glmJointLaw_eq`: the identity for general functions.
* `ProbabilityTheory.integral_twoSampleDensity_mul_overlap_eq`: the mean overlap.
* `ProbabilityTheory.integral_sq_overlap_sub_mul_twoSampleDensity_eq`: the variance of the overlap.
* `ProbabilityTheory.intervalIntegral_integral_sq_overlap_sub_mul_twoSampleDensity_le`: the overlap
  concentrates.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4 and Appendix A.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

/-- **The signal and a sample of the posterior law have the density of two samples.** Under the
joint law of the model, the hidden variables `z.1.2` and a sample `ξ` of their posterior law have
the density `twoSampleDensity` with respect to the reference laws. -/
theorem integral_integral_tilted_glmJointLaw_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 < f y s)
    (φ c d σ : ℝ) {F : ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) → E} (hF : StronglyMeasurable F)
    (hi : Integrable (fun p => twoSampleDensity 𝒫
      (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p • F p.2)
      (((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫))) :
    ∫ z, ∫ ξ, F (z.1.2, ξ) ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)))) ∂glmJointLaw ν f μ φ c d σ =
      ∫ p, twoSampleDensity 𝒫 (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p • F p.2
          ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫) := by
  obtain ⟨L, hL⟩ : ∃ L : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) → (ι → ℝ) × (κ → ℝ) → ℝ, ∀ z ξ,
      L z ξ = glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2)) :=
    ⟨_, fun _ _ => rfl⟩
  have hL0 (z ξ) : 0 < L z ξ := by
    rw [hL, glmProductLikelihood_def]
    exact mul_pos (Finset.prod_pos fun k _ => hf _ _) (exp_pos _)
  have hLm' := measurable_glmProductLikelihood_glmStatistic (κ := κ) (ι := ι) hfm φ c d σ
  have hLm : Measurable (Function.uncurry L) := by
    rw [show Function.uncurry L = fun z => _ from funext fun z => hL z.1 z.2]
    exact hLm'.comp (f := fun z : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
      ((z.1.2, z.2), z.1.1)) (by fun_prop)
  have hT : MeasurePreserving (fun z : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
      ((z.1.2, z.2), z.1.1)) (((Measure.pi fun _ => ν).prod γ).prod 𝒫)
        (Measure.prod (Measure.prod γ 𝒫) (Measure.pi fun _ => ν)) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc _ _ _)
  have hT' := hT.withDensity_comp hLm'.ennreal_ofReal.aemeasurable
  rw [← glmJointLaw_def] at hT'
  have hL2 (z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y)) (ξ) :
      glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)) =
        L (z.2, z.1.1) ξ := (hL (z.2, z.1.1) ξ).symm
  have hGm : StronglyMeasurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      ∫ ξ, F (z.1.2, ξ) ∂Measure.tilted 𝒫 (fun ξ => log (L (z.2, z.1.1) ξ)) :=
    stronglyMeasurable_integral_tilted_dep
      (hLm.comp (f := fun p : ((((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y)) ×
        ((ι → ℝ) × (κ → ℝ)) => ((p.1.2, p.1.1.1), p.2)) (by fun_prop)).log
      (hF.comp_measurable (g := fun p : ((((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) ×
        (κ → Y)) × ((ι → ℝ) × (κ → ℝ)) => (p.1.1.2, p.2)) (by fun_prop))
  simp only [hL2, Function.comp_def] at hT' ⊢
  rw [← hT'.integral_comp_of_aestronglyMeasurable hGm.aestronglyMeasurable]
  rw [← funext fun z => funext (hL z)] at hi ⊢
  exact integral_integral_tilted_log_eq (F := fun p => F p.2) hLm hL0 hi

omit [MeasurableSpace Y] in
/-- **The mean overlap in terms of the density of two samples.** -/
theorem integral_twoSampleDensity_mul_overlap_eq {h : Y → (κ → ℝ) × ℝ → ℝ} {m M : Y → ℝ} {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (y : Y)
    (φ c d σ : ℝ) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) :
    ∫ v, twoSampleDensity 𝒫 (fun (z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        h z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) ((y, g), v) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i, v.1.1 i * v.2.1 i) ∂Measure.prod 𝒫 𝒫 =
      glmOverlapIntegrand μ (h y) (glmParam φ c d σ g) := by
  have hi := integrable_comp_glmStatistic hB (hhc y) (hm y).le
    (nonneg_of_mem_Icc_mul_exp (hm y) (hh y)) (hh y) (glmParam φ c d σ g)
  have hx (i : ι) : Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) =>
      ξ.1 i * h y (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g))) 𝒫 :=
    hi.bdd_mul (c := B) (by fun_prop) ((ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i)
  have key := integral_prod_sum_mul_eq_sum_sq_integral_of_integrable 𝒫 Finset.univ
    (fun i ξ => ξ.1 i * h y (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g))) fun i _ => hx i
  rw [glmOverlapIntegrand_def, ← Finset.sum_div, ← key]
  rw [← mul_div_assoc, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [twoSampleDensity_def, ← glmPartition_def, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The product likelihoods satisfy the hypotheses on a general likelihood, and the density of two
samples of the posterior law is integrable. -/
private theorem integrable_twoSampleDensity_glmProductLikelihood {m M : Y → ℝ} {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hfc : ∀ y, Continuous (f y))
    (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (hM : Integrable M ν)
    (φ c d σ : ℝ) :
    (∀ y : κ → Y, Continuous (glmProductLikelihood f y)) ∧ Integrable (twoSampleDensity 𝒫
      (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))))
          (((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫)) := by
  have hhc (y : κ → Y) : Continuous (glmProductLikelihood f y) := by
    rw [funext (glmProductLikelihood_def f y)]
    have (k : κ) := hfc (y k)
    fun_prop
  exact ⟨hhc, integrable_twoSampleDensity_glmParam hB (measurable_glmProductLikelihood hfm) hhc
    (fun y => Finset.prod_pos fun k _ => hm (y k)) (glmProductLikelihood_mem_Icc hm hf)
      (.fintype_prod fun _ => hM) φ c d σ⟩

/-- **The second moment of the overlap in terms of the density of two samples.** The left-hand side
is the first factor in the bound `sq_integral_overlap_sub_mul_le` of the overlap term. On the
right-hand side is the variance of the overlap under the joint law of the model and the posterior
law. -/
theorem integral_sq_overlap_sub_mul_twoSampleDensity_eq [Nonempty ι] {m M : Y → ℝ} {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hfc : ∀ y, Continuous (f y))
    (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (hM : Integrable M ν)
    (φ c d σ : ℝ) :
    ∫ p, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i -
        ∫ y, ∫ g, glmOverlapIntegrand μ (glmProductLikelihood f y) (glmParam φ c d σ g) ∂γ
          ∂Measure.pi fun _ => ν) ^ 2 *
        twoSampleDensity 𝒫 (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
          glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p
          ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫) =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), ((∑ i, z.1.2.1 i * ξ.1 i) -
        ∫ z', ∫ ξ' : (ι → ℝ) × (κ → ℝ), ∑ i, z'.1.2.1 i * ξ'.1 i ∂Measure.tilted 𝒫 (fun ξ =>
            log (glmProductLikelihood f z'.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z'.1.1))))
          ∂glmJointLaw ν f μ φ c d σ) ^ 2 ∂Measure.tilted 𝒫 (fun ξ =>
            log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c d σ := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  obtain ⟨hhc, hTi⟩ := integrable_twoSampleDensity_glmProductLikelihood (κ := κ) (ι := ι) hB hfm hfc
    hm hf hM φ c d σ
  obtain ⟨T, hT⟩ : ∃ T : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ×
      (((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ))) → ℝ, ∀ p, T p = twoSampleDensity 𝒫
        (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
          glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p :=
    ⟨_, fun _ => rfl⟩
  rw [← funext hT] at hTi
  have key {G : ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) → ℝ} {K : ℝ} (hG : Measurable G)
      (hK : ∀ᵐ v ∂Measure.prod 𝒫 𝒫, ‖G v‖ ≤ K) :
      Integrable (fun p => T p * G p.2)
        (((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫)) ∧
      ∫ z, ∫ ξ, G (z.1.2, ξ) ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)))) ∂glmJointLaw ν f μ φ c d σ =
      ∫ p, T p * G p.2 ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫) := by
    have h1 : Integrable (fun p => T p * G p.2)
        (((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫)) :=
      hTi.mul_bdd (hG.comp measurable_snd).aestronglyMeasurable
        (Measure.quasiMeasurePreserving_snd.ae hK)
    refine ⟨h1, ?_⟩
    simp only [hT] at h1 ⊢
    exact integral_integral_tilted_glmJointLaw_eq hfm (fun y s => (hm y).trans_le (hf y s).1)
      φ c d σ hG.stronglyMeasurable h1
  have hS : Measurable fun v : ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
      ∑ i, v.1.1 i * v.2.1 i := by fun_prop
  have hb (q : ℝ) : ∀ᵐ v ∂Measure.prod 𝒫 𝒫, ‖∑ i, v.1.1 i * v.2.1 i - q‖ ≤
      Fintype.card ι * (|(Fintype.card ι : ℝ)⁻¹| * ∑ _i : ι, B * B +
        |(Fintype.card ι : ℝ)⁻¹ * q|) := by
    filter_upwards [ae_abs_overlap_sub_le hB ((Fintype.card ι : ℝ)⁻¹ * q)] with v h1
    rw [← mul_sub, norm_mul, norm_inv, RCLike.norm_natCast] at h1
    exact (inv_mul_le_iff₀ (by positivity)).1 h1
  obtain ⟨h1, h2⟩ := key hS (by simpa only [sub_zero] using hb 0)
  have hQ : ∫ y, ∫ g, glmOverlapIntegrand μ (glmProductLikelihood f y) (glmParam φ c d σ g) ∂γ
      ∂(Measure.pi fun _ => ν) = (Fintype.card ι : ℝ)⁻¹ *
        ∫ p, T p * ∑ i, p.2.1.1 i * p.2.2.1 i
          ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫) := by
    rw [← integral_const_mul, integral_prod _ (h1.const_mul _),
      integral_prod _ (h1.const_mul _).integral_prod_left]
    refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun g => ?_))
    simp only [← integral_twoSampleDensity_mul_overlap_eq hB hhc (fun y => Finset.prod_pos
      fun k _ => hm (y k)) (glmProductLikelihood_mem_Icc hm hf), ← hT, mul_left_comm]
  rw [h2, hQ]
  generalize ∫ p, T p * ∑ i, p.2.1.1 i * p.2.2.1 i
    ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫) = q
  rw [(key ((hS.sub_const q).pow_const 2) ((hb q).mono fun v h => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2)).2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [← hT]
  field_simp

/-- **Overlap concentration for two samples of the posterior law.** This is
`intervalIntegral_integral_glm_sq_overlap_sub_mean_le` for the normalized overlap and the density of
two samples. The variance of the log-partition function is at most `V`, and `δ` is a free
parameter. -/
theorem intervalIntegral_integral_sq_overlap_sub_mul_twoSampleDensity_le [Nonempty ι]
    {m M : Y → ℝ} {B : ℝ} (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f))
    (hfc : ∀ y, Continuous (f y)) (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y))
    (hM : Integrable M ν) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c σ : ℝ) {s δ V : ℝ} (hδ : 0 < δ)
    (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc 0 (2 * s + δ),
      MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
        log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c (√t) σ z.1.1))) 2
        (glmJointLaw ν f μ φ c (√t) σ) ∧
      Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
        log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c (√t) σ z.1.1));
        glmJointLaw ν f μ φ c (√t) σ] ≤ V) :
    ∫ t in s..2 * s, ∫ p, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i -
        ∫ y, ∫ g, glmOverlapIntegrand μ (glmProductLikelihood f y) (glmParam φ c (√t) σ g) ∂γ
          ∂Measure.pi fun _ => ν) ^ 2 *
        twoSampleDensity 𝒫 (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
          glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c (√t) σ z.2))) p
          ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫) ≤
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
      (4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * (4 * V) + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) +
      (4 * δ * (Fintype.card ι * B ^ 2) ^ 2 + 72 * (4 * V) * s / δ ^ 2)) := by
  simp only [integral_sq_overlap_sub_mul_twoSampleDensity_eq hB hfm hfc hm hf hM,
    intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral_integral_glm_sq_overlap_sub_mean_le
    (hB.exists.elim fun x hx => (abs_nonneg x).trans hx) hB hfm
    (fun y s => (hm y).trans_le (hf y s).1) (fun y s => (hf y s).2) h1 φ c σ hδ hδs hV)
    (by positivity)

end ProbabilityTheory
