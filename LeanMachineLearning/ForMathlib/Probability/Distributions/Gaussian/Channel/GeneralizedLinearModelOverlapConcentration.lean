/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.DensityOverlapConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelFreeEntropyVariance
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Overlap concentration in a generalized linear model with a side channel

The interpolating generalized linear model observes the values `y k`, whose density `f` depends on
the signal `x` through a Gaussian design, and the signal itself through a Gaussian side channel of
strength `t`. If the log-partition function has a variance of order `n`, then the overlap
`∑ i, x i * x' i` of the signal and a sample `x'` from the posterior concentrates, on average over
the strength `t`. The design, the known noise and the observations are the data of an inference
problem with a likelihood, so this is a case of the general theorem in
`DensityOverlapConcentration.lean`.

## Main results

* `ProbabilityTheory.integral_log_glmPartition_add_mul_sub_le`: half of the mean overlap is the
  slope of a supporting line of the free entropy.
* `ProbabilityTheory.intervalIntegral_integral_glm_sq_overlap_sub_mean_le`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix E.2.
-/

public section

open MeasureTheory Real Set Function

namespace ProbabilityTheory

variable {κ ι Y : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Y] {ν : Measure Y}
  [SigmaFinite ν] {f : Y → ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The law of the hidden variables: the signal and the hidden noise. -/
local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- The reference law of the data: the design, the known noise and the observations. -/
local notation "ρ[" κ "," ι "," ν "]" => Measure.prod
  (Measure.prod (Measure.pi fun _ : κ × ι => gaussianReal 0 1)
    (Measure.pi fun _ : κ => gaussianReal 0 1)) (Measure.pi fun _ : κ => ν)

/-- The regrouping of the data and the side channel into the Gaussian parameters. -/
private theorem measurePreserving_glmData :
    MeasurePreserving (fun p : ((((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × (ι → ℝ)) ×
        ((ι → ℝ) × (κ → ℝ)) =>
      (((Sum.elim p.1.1.1.1 (Sum.elim p.1.1.1.2 p.1.2) : (κ × ι) ⊕ κ ⊕ ι → ℝ), p.2), p.1.1.2))
      ((ρ[κ,ι,ν].prod (Measure.pi fun _ => gaussianReal 0 1)).prod 𝒫)
      (((Measure.pi fun _ => gaussianReal 0 1).prod 𝒫).prod (Measure.pi fun _ => ν)) := by
  have s1 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : κ ⊕ ι => ℝ)
    fun _ => gaussianReal 0 1
  have s2 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : (κ × ι) ⊕ κ ⊕ ι => ℝ)
    fun _ => gaussianReal 0 1
  have h1 := (s2.comp ((MeasurePreserving.id _).prod s1)).comp (measurePreserving_prodAssoc
    (Measure.pi fun _ : κ × ι => gaussianReal 0 1) (Measure.pi fun _ : κ => gaussianReal 0 1)
    (Measure.pi fun _ : ι => gaussianReal 0 1))
  have h2 := (h1.prod (MeasurePreserving.id (Measure.pi fun _ : κ => ν))).comp
    (measurePreserving_prodRightComm _ _ _)
  have h3 := (measurePreserving_prodRightComm _ _ _).comp (h2.prod (MeasurePreserving.id 𝒫))
  convert! h3 using 1

/-- The likelihood with the side channel is the likelihood of the interpolating model. -/
private theorem measurePreserving_glmData_withDensity (hfm : Measurable (Function.uncurry f))
    (φ c d σ : ℝ) {H : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × (ι → ℝ) → (ι → ℝ) × (κ → ℝ) → ℝ}
    (hH : ∀ r ξ, exp (H r ξ) = glmProductLikelihood f r.1.2 (glmStatistic ξ.1 ξ.2
        (glmParam φ c d σ (Sum.elim r.1.1.1 (Sum.elim r.1.1.2 r.2))))) :
    MeasurePreserving (fun p : ((((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × (ι → ℝ)) ×
        ((ι → ℝ) × (κ → ℝ)) =>
      (((Sum.elim p.1.1.1.1 (Sum.elim p.1.1.1.2 p.1.2) : (κ × ι) ⊕ κ ⊕ ι → ℝ), p.2), p.1.1.2))
      (((ρ[κ,ι,ν].prod (Measure.pi fun _ => gaussianReal 0 1)).prod 𝒫).withDensity fun p =>
        ENNReal.ofReal (exp (H p.1 p.2))) (glmJointLaw ν f μ φ c d σ) := by
  rw [glmJointLaw_def]
  simp only [hH]
  exact measurePreserving_glmData.withDensity_comp
    (measurable_glmProductLikelihood_glmStatistic hfm φ c d σ).ennreal_ofReal.aemeasurable

/-- Averages over the posterior and the joint law, in terms of the data and the side channel. -/
private theorem integral_integral_tilted_glm_eq (hfm : Measurable (Function.uncurry f))
    (φ c d σ : ℝ) {H : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × (ι → ℝ) → (ι → ℝ) × (κ → ℝ) → ℝ}
    (hH : ∀ r ξ, exp (H r ξ) = glmProductLikelihood f r.1.2 (glmStatistic ξ.1 ξ.2
        (glmParam φ c d σ (Sum.elim r.1.1.1 (Sum.elim r.1.1.2 r.2)))))
    {G : (ι → ℝ) × (κ → ℝ) → (ι → ℝ) × (κ → ℝ) → ℝ} (hG : Measurable (Function.uncurry G)) :
    ∫ z, ∫ ξ, G z.1.2 ξ ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)))) ∂glmJointLaw ν f μ φ c d σ =
      ∫ p, ∫ ξ, G p.2 ξ ∂Measure.tilted 𝒫 (H p.1)
        ∂((ρ[κ,ι,ν].prod (Measure.pi fun _ => gaussianReal 0 1)).prod 𝒫).withDensity fun p =>
          ENNReal.ofReal (exp (H p.1 p.2)) := by
  obtain ⟨L, hL⟩ : ∃ L : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) →
      (ι → ℝ) × (κ → ℝ) → ℝ, ∀ z ξ, L z ξ =
        log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))) :=
    ⟨_, fun _ _ => rfl⟩
  have hLm : Measurable fun p : ((((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y)) ×
      ((ι → ℝ) × (κ → ℝ)) => L p.1 p.2 := by
    have h := measurable_glmProductLikelihood (κ := κ) hfm
    simp only [hL]
    fun_prop
  have hLH (r : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × (ι → ℝ)) (ζ : (ι → ℝ) × (κ → ℝ)) :
      L ((Sum.elim r.1.1.1 (Sum.elim r.1.1.2 r.2), ζ), r.1.2) = H r :=
    funext fun ξ => by rw [hL, ← hH, log_exp]
  have hT := measurePreserving_glmData_withDensity (ν := ν) (μ := μ) hfm φ c d σ hH
  simp only [← hL]
  clear hL
  have hF : Measurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      ∫ ξ, G z.1.2 ξ ∂Measure.tilted 𝒫 (L z) :=
    measurable_integral_tilted_dep (Y := fun (z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) ×
        ((ι → ℝ) × (κ → ℝ))) × (κ → Y)) ξ => G z.1.2 ξ) hLm (by fun_prop)
  rw [← hT.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable]
  simp only [hLH]

/-- The log-likelihood of the observations is measurable in the data and the hidden variables. -/
private theorem measurable_log_glmData (hfm : Measurable (Function.uncurry f)) (φ c σ : ℝ) :
    Measurable fun p : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × ((ι → ℝ) × (κ → ℝ)) =>
      log (∏ k, f (p.1.2 k)
        (∑ i, φ * p.1.1.1 (k, i) * p.2.1 i + c * p.1.1.2 k + σ * p.2.2 k)) :=
  (Finset.measurable_fun_prod _ fun k _ => hfm.comp
    (f := fun p : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × ((ι → ℝ) × (κ → ℝ)) =>
      (p.1.2 k, ∑ i, φ * p.1.1.1 (k, i) * p.2.1 i + c * p.1.1.2 k + σ * p.2.2 k))
    (by fun_prop)).log

/-- The generalized linear model with a side channel is an inference problem with a likelihood
`exp E`, where the side channel observes the coordinates `v i` of the signal. -/
private theorem exists_glm_energy (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 < f y s)
    {M : Y → ℝ} (hM : ∀ y s, f y s ≤ M y) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c σ : ℝ) :
    ∃ (E : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) → (ι → ℝ) × (κ → ℝ) → ℝ)
      (v : ι → (ι → ℝ) × (κ → ℝ) → ℝ), Measurable (Function.uncurry E) ∧ (∀ i, Measurable (v i)) ∧
      (∀ i ξ, v i ξ = ξ.1 i) ∧
      (∀ d r ξ, exp (sideChannelEnergy E v d r ξ) = glmProductLikelihood f r.1.2
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ (Sum.elim r.1.1.1 (Sum.elim r.1.1.2 r.2))))) ∧
      (∀ ω, Integrable (fun ξ => exp (E ω ξ)) 𝒫) ∧
      IsProbabilityMeasure ((ρ[κ,ι,ν].prod 𝒫).withDensity
        fun p => ENNReal.ofReal (exp (E p.1 p.2))) := by
  obtain ⟨E, hE⟩ : ∃ E : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) → (ι → ℝ) × (κ → ℝ) → ℝ, ∀ ω ξ,
      E ω ξ = log (∏ k, f (ω.2 k) (∑ i, φ * ω.1.1 (k, i) * ξ.1 i + c * ω.1.2 k + σ * ξ.2 k)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → (ι → ℝ) × (κ → ℝ) → ℝ, ∀ i ξ, v i ξ = ξ.1 i := ⟨_, fun _ _ => rfl⟩
  have hexp (d : ℝ) (r) (ξ) : exp (sideChannelEnergy E v d r ξ) =
      glmProductLikelihood f r.1.2 (glmStatistic ξ.1 ξ.2
        (glmParam φ c d σ (Sum.elim r.1.1.1 (Sum.elim r.1.1.2 r.2)))) := by
    rw [sideChannelEnergy_def, hE, exp_add, exp_log (Finset.prod_pos fun k _ => hf _ _)]
    simp only [glmProductLikelihood_def, glmStatistic_apply, glmParam_def, Sum.elim_inl,
      Sum.elim_inr, hv, Finset.sum_sub_distrib, mul_pow, Finset.mul_sum, Finset.sum_div,
      mul_left_comm, mul_assoc]
  have hT (d : ℝ) := measurePreserving_glmData_withDensity (ν := ν) (μ := μ) hfm φ c d σ (hexp d)
  have hEm : Measurable (Function.uncurry E) := by
    simp only [Function.uncurry_def, hE]
    exact measurable_log_glmData hfm φ c σ
  have hvm (i : ι) : Measurable (v i) := by
    rw [funext (hv i)]
    fun_prop
  have hi (ω) : Integrable (fun ξ => exp (E ω ξ)) 𝒫 := by
    refine .of_bound (hEm.of_uncurry_left.exp).aestronglyMeasurable (∏ k, M (ω.2 k))
      (.of_forall fun ξ => ?_)
    rw [norm_of_nonneg (exp_pos _).le, hE, exp_log (Finset.prod_pos fun k _ => hf _ _)]
    exact Finset.prod_le_prod₀ (fun k _ => (hf _ _).le) fun k _ => hM _ _
  refine ⟨E, v, hEm, hvm, hv, hexp, hi, ?_⟩
  have h0 := isProbabilityMeasure_glmJointLaw (κ := κ) (ι := ι) (μ := μ) hfm
    (fun y s => (hf y s).le) h1 φ c 0 σ
  have h2 := (hT 0).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, h0.measure_univ] at h2
  exact isProbabilityMeasure_withDensity_exp_of_sideChannel hEm hvm ⟨h2⟩

/-- **The mean overlap is the slope of a supporting line of the free entropy**, for the generalized
linear model with a side channel of strength `t`. The coordinates of the signal are bounded by `B`,
the density `f` of the observations is positive and bounded by `M y`, and the log-partition function
of the model without the side channel is integrable. -/
theorem integral_log_glmPartition_add_mul_sub_le {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 < f y s)
    {M : Y → ℝ} (hM : ∀ y s, f y s ≤ M y) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c σ : ℝ)
    (h0 : Integrable (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c 0 σ z.1.1)))
      (glmJointLaw ν f μ φ c 0 σ))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ z, log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c (√t) σ z.1.1))
        ∂glmJointLaw (κ := κ) (ι := ι) ν f μ φ c (√t) σ +
      (∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), ∑ i, z.1.2.1 i * ξ.1 i ∂Measure.tilted 𝒫 (fun ξ =>
          log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c (√t) σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c (√t) σ) / 2 * (s - t) ≤
      ∫ z, log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c (√s) σ z.1.1))
        ∂glmJointLaw (κ := κ) (ι := ι) ν f μ φ c (√s) σ := by
  obtain ⟨E, v, hEm, hvm, hv, hexp, hi, hP⟩ := exists_glm_energy (κ := κ) (ι := ι) (μ := μ) hfm hf
    hM h1 φ c σ
  have hvb (i : ι) : ∀ᵐ ξ ∂𝒫, |v i ξ| ≤ B := by
    simp only [hv]
    exact (ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i
  have hT (d : ℝ) := measurePreserving_glmData_withDensity (ν := ν) (μ := μ) hfm φ c d σ (hexp d)
  have hL (d : ℝ) : Measurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1)) :=
    (measurable_log_glmPartition hfm φ c d σ).comp
      (measurable_fst.fst.prodMk measurable_snd)
  have hZ (d : ℝ) : ∫ z, log (glmPartition μ (glmProductLikelihood f z.2)
        (glmParam φ c d σ z.1.1)) ∂glmJointLaw (κ := κ) (ι := ι) ν f μ φ c d σ =
      ∫ p, log (∫ ξ, exp (sideChannelEnergy E v d p.1 ξ) ∂𝒫)
        ∂((ρ[κ,ι,ν].prod (Measure.pi fun _ => gaussianReal 0 1)).prod 𝒫).withDensity fun p =>
          ENNReal.ofReal (exp (sideChannelEnergy E v d p.1 p.2)) := by
    rw [← (hT d).integral_comp_of_aestronglyMeasurable (hL d).aestronglyMeasurable]
    simp only [glmPartition_def, hexp]
  have h0' : Integrable (fun p : (((κ × ι → ℝ) × (κ → ℝ)) × (κ → Y)) × ((ι → ℝ) × (κ → ℝ)) =>
      log (∫ ξ, exp (E p.1 ξ) ∂𝒫)) ((ρ[κ,ι,ν].prod 𝒫).withDensity
        fun p => ENNReal.ofReal (exp (E p.1 p.2))) := by
    have h := (measurePreserving_sideChannel hEm hvm 0).integrable_comp_of_integrable
      ((hT 0).integrable_comp_of_integrable h0)
    simp only [Function.comp_def, glmPartition_def, ← hexp, sideChannelEnergy_def, zero_mul,
      mul_zero, add_zero, zero_pow two_ne_zero, zero_div, sub_zero, Finset.sum_const_zero] at h
    refine (measurePreserving_fst.integrable_comp ?_).1 h
    exact (hEm.exp.stronglyMeasurable.integral_prod_right'.measurable.log.comp
      measurable_fst).aestronglyMeasurable
  have h := integral_log_sideChannelEnergy_add_mul_sub_le hEm hi hP hvm hB0 hvb h0' ht hs
  rw [hZ, hZ, integral_integral_tilted_glm_eq (ν := ν) (μ := μ) hfm φ c (√t) σ (hexp (√t))
    (G := fun ζ ξ => ∑ i, ζ.1 i * ξ.1 i) (by fun_prop)]
  simpa only [hv] using h

/-- **The moments of the overlap are nonnegative, and nondecreasing in the strength of the side
channel**, for the generalized linear model with a side channel of strength `d ^ 2` or `e ^ 2`. The
coordinates of the signal are bounded by `B`, and the density `f` of the observations is positive
and bounded by `M y`. -/
theorem integral_integral_tilted_glm_overlap_pow_nonneg_and_mono {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 < f y s)
    {M : Y → ℝ} (hM : ∀ y s, f y s ≤ M y) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c σ : ℝ) {d e : ℝ}
    (hde : |d| ≤ e) (k : ℕ) :
    0 ≤ ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), (∑ i, z.1.2.1 i * ξ.1 i) ^ k ∂Measure.tilted 𝒫 (fun ξ =>
          log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c d σ ∧
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), (∑ i, z.1.2.1 i * ξ.1 i) ^ k ∂Measure.tilted 𝒫 (fun ξ =>
          log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c d σ ≤
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), (∑ i, z.1.2.1 i * ξ.1 i) ^ k ∂Measure.tilted 𝒫 (fun ξ =>
          log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c e σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c e σ := by
  obtain ⟨E, v, hEm, hvm, hv, hexp, hi, hP⟩ := exists_glm_energy (κ := κ) (ι := ι) (μ := μ) hfm hf
    hM h1 φ c σ
  have hvb (i : ι) : ∀ᵐ ξ ∂𝒫, |v i ξ| ≤ B := by
    simp only [hv]
    exact (ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i
  have hG (d : ℝ) := integral_integral_tilted_glm_eq (ν := ν) (μ := μ) hfm φ c d σ (hexp d)
    (G := fun ζ ξ => (∑ i, ζ.1 i * ξ.1 i) ^ k) (by fun_prop)
  rw [hG, hG]
  simpa only [hv] using
    integral_integral_tilted_overlap_pow_nonneg_and_mono hEm hi hP hvm hB0 hvb hde k

/-- **Overlap concentration in the generalized linear model with a side channel.** The coordinates
of the signal are bounded by `B`, the density `f` of the observations is positive and bounded by
`M y`, and the side channel has the strength `t`. The log-partition function is square integrable
with a variance of at most `V` for all `t ∈ [0, 2 s + δ]`; such a bound of order `n` is in
`memLp_and_variance_log_glmPartition_le`. Then the overlap `∑ i, x i * x' i` of the signal and a
sample from the posterior is close to its mean in quadratic mean, on average over `t ∈ [s, 2 s]`. -/
theorem intervalIntegral_integral_glm_sq_overlap_sub_mean_le {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 < f y s)
    {M : Y → ℝ} (hM : ∀ y s, f y s ≤ M y) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c σ : ℝ)
    {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc 0 (2 * s + δ),
      MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
        log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c (√t) σ z.1.1))) 2
        (glmJointLaw ν f μ φ c (√t) σ) ∧
      Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
        log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c (√t) σ z.1.1));
        glmJointLaw ν f μ φ c (√t) σ] ≤ V) :
    ∫ t in s..2 * s, ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), ((∑ i, z.1.2.1 i * ξ.1 i) -
        ∫ z', ∫ ξ' : (ι → ℝ) × (κ → ℝ), ∑ i, z'.1.2.1 i * ξ'.1 i ∂Measure.tilted 𝒫 (fun ξ =>
            log (glmProductLikelihood f z'.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c (√t) σ z'.1.1))))
          ∂glmJointLaw ν f μ φ c (√t) σ) ^ 2 ∂Measure.tilted 𝒫 (fun ξ =>
            log (glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c (√t) σ z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ φ c (√t) σ ≤
      4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * (4 * V) + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) +
      (4 * δ * (Fintype.card ι * B ^ 2) ^ 2 + 72 * (4 * V) * s / δ ^ 2) := by
  obtain ⟨E, v, hEm, hvm, hv, hexp, hi, hP⟩ := exists_glm_energy (κ := κ) (ι := ι) (μ := μ) hfm hf
    hM h1 φ c σ
  have hvb (i : ι) : ∀ᵐ ξ ∂𝒫, |v i ξ| ≤ B := by
    simp only [hv]
    exact (ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i
  have hT (d : ℝ) := measurePreserving_glmData_withDensity (ν := ν) (μ := μ) hfm φ c d σ (hexp d)
  have h := intervalIntegral_integral_tilted_sq_overlap_sub_mean_le hEm hi hP hvm hB0 hvb hδ hδs
    (V := V) fun t ht => by
      have hc := (hV t ht).1.comp_measurePreserving (hT (√t))
      have hc2 := ((hT (√t)).variance_fun_comp
        (hV t ht).1.aestronglyMeasurable.aemeasurable).trans_le (hV t ht).2
      simp only [Function.comp_def, glmPartition_def, ← hexp] at hc hc2
      exact ⟨hc, hc2⟩
  have hG (d : ℝ) {G : (ι → ℝ) × (κ → ℝ) → (ι → ℝ) × (κ → ℝ) → ℝ}
      (hG : Measurable (Function.uncurry G)) :=
    integral_integral_tilted_glm_eq (ν := ν) (μ := μ) hfm φ c d σ (hexp d) hG
  have hm : Measurable fun p : ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
      ∑ i, p.1.1 i * p.2.1 i := by fun_prop
  have h2 (t C : ℝ) := hG (√t)
    (G := fun ζ ξ => ((∑ i, ζ.1 i * ξ.1 i) - C) ^ 2) ((hm.sub_const C).pow_const 2)
  have h3 (t : ℝ) := hG (√t) (G := fun ζ ξ => ∑ i, ζ.1 i * ξ.1 i) hm
  simp only [h2, h3]
  simpa only [hv] using h

end ProbabilityTheory
