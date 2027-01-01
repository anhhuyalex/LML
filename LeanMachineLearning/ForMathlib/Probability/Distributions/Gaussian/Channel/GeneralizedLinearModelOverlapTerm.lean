/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.TwoSampleDensity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelObservations
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelReplica

/-!
# The overlap term in the derivative of the free entropy of a generalized linear model

The derivative of the free entropy along the adaptive interpolation
(`ProbabilityTheory.glmEntropyDeriv_interpolation_eq`) contains the overlap of two samples of the
posterior law minus a number `q`, times a function of the derivatives of the likelihood. This file
bounds the mean of this term by the Cauchy–Schwarz inequality. The first factor is the second
moment of the overlap minus `q`, which is small by the concentration of the overlap.

## Main results

* `ProbabilityTheory.integral_mul_integral_glmPartition_le`: means of functions of the observation.
* `ProbabilityTheory.integrable_mul_glmPartition_glmParam`: integrability of such functions.
* `ProbabilityTheory.integrable_twoSampleDensity_glmParam`: the density of two samples is
  integrable.
* `ProbabilityTheory.sq_integral_overlap_sub_mul_le`: the bound of the overlap term.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {h : Y → (κ → ℝ) × ℝ → ℝ}
  {m M : Y → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

/-- **The mean of a function of the observation.** If the mean of `Ψ` under every
likelihood is at most `K`, then so is the mean with respect to the law of the model. -/
theorem integral_mul_integral_glmPartition_le (hhm : Measurable (Function.uncurry h))
    (hh0 : ∀ y u, 0 ≤ h y u) (hhM : ∀ y u, h y u ≤ M y * exp u.2) {Ψ : Y → ℝ}
    (hΨ : Measurable Ψ) (hi : Integrable (fun y => Ψ y * M y) ν) {K : ℝ}
    (hK : ∀ u, ∫ y, Ψ y * h y u ∂ν ≤ K * exp u.2) (φ c d σ : ℝ) :
    ∫ y, Ψ y * ∫ g, glmPartition μ (h y) (glmParam φ c d σ g) ∂γ ∂ν ≤ K := by
  obtain ⟨h2, h3⟩ := integrable_and_integral_mul_exp_glmStatistic_snd (κ := κ) (ι := ι) (μ := μ)
    (integrable_const (1 : ℝ)) φ c d σ
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h2 h3
  have hm : Measurable fun q : Y × (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) =>
      (q.1, glmStatistic q.2.2.1 q.2.2.2 (glmParam φ c d σ q.2.1)) := by
    simp only [glmStatistic_apply, glmParam_def]
    fun_prop
  have hJ : Integrable (fun q : Y × (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) =>
      Ψ q.1 * h q.1 (glmStatistic q.2.2.1 q.2.2.2 (glmParam φ c d σ q.2.1)))
      (ν.prod (Measure.prod γ 𝒫)) := by
    refine (hi.mul_prod h2).mono ((hΨ.comp measurable_fst).mul (hhm.comp hm)).aestronglyMeasurable
      (.of_forall fun q => ?_)
    have h4 := hhM q.1 (glmStatistic q.2.2.1 q.2.2.2 (glmParam φ c d σ q.2.1))
    rw [norm_mul, mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (by
      rw [norm_of_nonneg (hh0 _ _)]
      exact h4.trans (le_abs_self _)) (norm_nonneg _)
  calc ∫ y, Ψ y * ∫ g, glmPartition μ (h y) (glmParam φ c d σ g) ∂γ ∂ν
      = ∫ y, ∫ q, Ψ y * h y (glmStatistic q.2.1 q.2.2 (glmParam φ c d σ q.1))
          ∂Measure.prod γ 𝒫 ∂ν := by
        refine integral_congr_ae (hJ.prod_right_ae.mono fun y h5 => ?_)
        simp only [integral_prod _ h5, integral_const_mul, glmPartition_def]
    _ = ∫ q, ∫ y, Ψ y * h y (glmStatistic q.2.1 q.2.2 (glmParam φ c d σ q.1)) ∂ν
          ∂Measure.prod γ 𝒫 := integral_integral_swap hJ
    _ ≤ ∫ q, K * exp (glmStatistic q.2.1 q.2.2 (glmParam φ c d σ q.1)).2
          ∂Measure.prod γ 𝒫 :=
        integral_mono hJ.integral_prod_right (h2.const_mul K) fun q => hK _
    _ = K := by rw [integral_const_mul, h3, mul_one]

omit [SFinite ν] in
/-- A function `Ψ` of the observation times the partition function is integrable with respect to the
reference law of the observation and the Gaussian parameters if `Ψ * M` is integrable, where `M` is
the bound of the likelihood. -/
theorem integrable_mul_glmPartition_glmParam (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) {Ψ : Y → ℝ} (hΨ : Measurable Ψ)
    (hi : Integrable (fun y => Ψ y * M y) ν) (φ c d σ : ℝ) :
    Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      Ψ z.1 * glmPartition μ (h z.1) (glmParam φ c d σ z.2)) (ν.prod γ) := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  refine integrable_comp_glmParam_prod (b := fun y => |Ψ y * M y|)
    (G := fun y p => Ψ y * glmPartition μ (h y) p) hB0 (fun y => abs_nonneg _) hi.abs
    ((hΨ.comp measurable_fst).mul (measurable_uncurry_glmPartition hhm)) (fun y p => ?_) φ c d σ
  have hM := nonneg_of_mem_Icc_mul_exp (hm y) (hh y)
  have h1 := glmPartition_mem_Icc hB (hhc y) (hm y).le hM (hh y) p
  have h2 := abs_of_nonneg ((mul_pos (hm y) (exp_pos _)).le.trans h1.1)
  simp only [abs_mul, h2, abs_of_nonneg hM, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
    hM)) (abs_nonneg _)
  linarith [glmSideBound_nonneg hB0 p]

/-- The likelihood at the hidden variables `ξ` is integrable with respect to the prior, for all
observations and Gaussian parameters, and it is jointly measurable. -/
private theorem measurable_integrable_glm_likelihood (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (φ c d σ : ℝ) :
    Measurable (Function.uncurry fun (z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (ξ : (ι → ℝ) × (κ → ℝ)) =>
      h z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) ∧
    ∀ z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ), Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) =>
      h z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) 𝒫 := by
  refine ⟨hhm.comp (f := fun z : (Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
    (z.1.1, glmStatistic z.2.1 z.2.2 (glmParam φ c d σ z.1.2))) ?_, fun z =>
      integrable_comp_glmStatistic hB (hhc z.1) (hm z.1).le
        (nonneg_of_mem_Icc_mul_exp (hm z.1) (hh z.1)) (hh z.1) _⟩
  simp only [glmStatistic_apply, glmParam_def]
  fun_prop

/-- The density of two samples of the posterior law of the model is integrable. -/
theorem integrable_twoSampleDensity_glmParam (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (hM : Integrable M ν)
    (φ c d σ : ℝ) :
    Integrable (twoSampleDensity 𝒫 (fun (z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
      h z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))))
        ((ν.prod γ).prod (Measure.prod 𝒫 𝒫)) := by
  obtain ⟨h1, h2⟩ := measurable_integrable_glm_likelihood (κ := κ) (ι := ι) hB hhm hhc hm hh φ c d σ
  have h3 := integrable_mul_glmPartition_glmParam (κ := κ) (ι := ι) (Ψ := fun _ => (1 : ℝ)) hB hhm
    hhc hm hh measurable_const (by simpa only [one_mul] using hM) φ c d σ
  have h4 := (integrable_and_integral_mul_twoSampleDensity (Ψ := fun _ => (1 : ℝ)) h1
    (fun z ξ => (mul_pos (hm _) (exp_pos _)).le.trans (hh _ _).1) h2 aestronglyMeasurable_const
    (by simpa only [← glmPartition_def] using h3)).1
  simpa only [one_mul] using h4

/-- The sum over the observations of the products of the derivatives at two samples is jointly
measurable. -/
private theorem measurable_sum_fderiv_mul_fderiv [DecidableEq κ]
    (hhm : Measurable (Function.uncurry h)) (H : ∀ y, Differentiable ℝ (h y)) (φ b d σ : ℝ) :
    Measurable fun p : (Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ×
      (((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ))) =>
        ∑ k, fderiv ℝ (h p.1.1) (glmStatistic p.2.1.1 p.2.1.2 (glmParam φ b d σ p.1.2))
            (Pi.single k 1, 0) *
          fderiv ℝ (h p.1.1) (glmStatistic p.2.2.1 p.2.2.2 (glmParam φ b d σ p.1.2))
            (Pi.single k 1, 0) := by
  have hst : Measurable fun z : (Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
      (z.1.1, glmStatistic z.2.1 z.2.2 (glmParam φ b d σ z.1.2)) := by
    simp only [glmStatistic_apply, glmParam_def]
    fun_prop
  have hdm (k : κ) : Measurable fun z : (Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) × ((ι → ℝ) × (κ → ℝ)) =>
      fderiv ℝ (h z.1.1) (glmStatistic z.2.1 z.2.2 (glmParam φ b d σ z.1.2))
        (Pi.single k 1, 0) :=
    (stronglyMeasurable_uncurry_fderiv_apply hhm.stronglyMeasurable H
      (Pi.single k 1, 0)).measurable.comp hst
  exact Finset.measurable_fun_sum _ fun k _ =>
    ((hdm k).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((hdm k).comp (measurable_fst.prodMk measurable_snd.snd))

/-- **The overlap term of the derivative.** Let the sum over the observations of the products of the
derivatives of the likelihood at two samples be at most `c y` times the product of the likelihoods.
Then the square of the mean of the overlap minus `q` times the difference of the sum and
`n * r * h * h` is at most the second moment of the overlap minus `q` under the law of two posterior
samples, times a bound `K` of the second moment of `c y + n * |r|`. -/
theorem sq_integral_overlap_sub_mul_le [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (H : ∀ y, Differentiable ℝ (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) {c : Y → ℝ} (hcm : Measurable c)
    (hc0 : ∀ y, 0 ≤ c y)
    (hc : ∀ y u u', |∑ k, fderiv ℝ (h y) u (Pi.single k 1, 0) *
      fderiv ℝ (h y) u' (Pi.single k 1, 0)| ≤ c y * (h y u * h y u')) {q r K : ℝ}
    (hM : Integrable M ν) (hi : Integrable (fun y => (c y + Fintype.card ι * |r|) ^ 2 * M y) ν)
    (hK : ∀ u, ∫ y, (c y + Fintype.card ι * |r|) ^ 2 * h y u ∂ν ≤ K * exp u.2) (φ b d σ : ℝ) :
    Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      (∫ v, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, v.1.1 i * v.2.1 i - q) *
        (∑ k, fderiv ℝ (h z.1) (glmStatistic v.1.1 v.1.2 (glmParam φ b d σ z.2))
            (Pi.single k 1, 0) *
          fderiv ℝ (h z.1) (glmStatistic v.2.1 v.2.2 (glmParam φ b d σ z.2)) (Pi.single k 1, 0) -
            Fintype.card ι * r * (h z.1 (glmStatistic v.1.1 v.1.2 (glmParam φ b d σ z.2)) *
              h z.1 (glmStatistic v.2.1 v.2.2 (glmParam φ b d σ z.2)))) ∂Measure.prod 𝒫 𝒫) /
                glmPartition μ (h z.1) (glmParam φ b d σ z.2)) (ν.prod γ) ∧
    (∫ z, (∫ v, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, v.1.1 i * v.2.1 i - q) *
        (∑ k, fderiv ℝ (h z.1) (glmStatistic v.1.1 v.1.2 (glmParam φ b d σ z.2))
            (Pi.single k 1, 0) *
          fderiv ℝ (h z.1) (glmStatistic v.2.1 v.2.2 (glmParam φ b d σ z.2)) (Pi.single k 1, 0) -
            Fintype.card ι * r * (h z.1 (glmStatistic v.1.1 v.1.2 (glmParam φ b d σ z.2)) *
              h z.1 (glmStatistic v.2.1 v.2.2 (glmParam φ b d σ z.2)))) ∂Measure.prod 𝒫 𝒫) /
                glmPartition μ (h z.1) (glmParam φ b d σ z.2) ∂ν.prod γ) ^ 2 ≤
      (∫ p, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i - q) ^ 2 *
        twoSampleDensity 𝒫 (fun (z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
          h z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ b d σ z.2)))
            p ∂(ν.prod γ).prod (Measure.prod 𝒫 𝒫)) * K := by
  have hpos (y u) : 0 < h y u := (mul_pos (hm y) (exp_pos _)).trans_le (hh y u).1
  obtain ⟨L, hL⟩ : ∃ L : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) → (ι → ℝ) × (κ → ℝ) → ℝ, ∀ z ξ,
      L z ξ = h z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ b d σ z.2)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hLm, hLi⟩ := measurable_integrable_glm_likelihood (κ := κ) (ι := ι) hB hhm
    (fun y => (H y).continuous) hm hh φ b d σ
  simp only [← hL] at hLm hLi
  have hL0 (z ξ) : 0 ≤ L z ξ := hL z ξ ▸ (hpos _ _).le
  have hZ (z) : ∫ ξ, L z ξ ∂𝒫 = glmPartition μ (h z.1) (glmParam φ b d σ z.2) := by
    simp only [hL, glmPartition_def]
  have hΨ {Ψ : Y → ℝ} (hΨm : Measurable Ψ) (hΨi : Integrable (fun y => Ψ y * M y) ν) :=
    integrable_mul_glmPartition_glmParam (κ := κ) (ι := ι) hB hhm
      (fun y => (H y).continuous) hm hh hΨm hΨi φ b d σ
  have hXi : Integrable (fun p => ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i - q) ^ 2 *
      twoSampleDensity 𝒫 L p) ((ν.prod γ).prod (Measure.prod 𝒫 𝒫)) := by
    have hd := integrable_twoSampleDensity_glmParam (κ := κ) (ι := ι) hB hhm
      (fun y => (H y).continuous) hm hh hM φ b d σ
    rw [← funext fun z => funext (hL z)] at hd
    refine hd.bdd_mul (c := (|(Fintype.card ι : ℝ)⁻¹| * ∑ _i : ι, B * B + |q|) ^ 2)
      (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_abs_overlap_sub_le hB q)] with p h1
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hWm := hcm.add_const (Fintype.card ι * |r|)
  have hKb := integral_mul_integral_glmPartition_le (κ := κ) (ι := ι) (μ := μ) hhm
    (fun y u => (hpos y u).le) (fun y u => (hh y u).2) (hWm.pow_const 2) hi hK φ b d σ
  have hfin := sq_integral_integral_mul_div_le hLm hL0 hLi
    (D := fun p => ∑ k, fderiv ℝ (h p.1.1) (glmStatistic p.2.1.1 p.2.1.2 (glmParam φ b d σ p.1.2))
        (Pi.single k 1, 0) * fderiv ℝ (h p.1.1) (glmStatistic p.2.2.1 p.2.2.2
          (glmParam φ b d σ p.1.2)) (Pi.single k 1, 0) -
            Fintype.card ι * r * (L p.1 p.2.1 * L p.1 p.2.2)) (by fun_prop)
    ((measurable_sum_fderiv_mul_fderiv hhm H φ b d σ).sub
      (((hLm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (hLm.comp (measurable_fst.prodMk measurable_snd.snd))).const_mul _)).aestronglyMeasurable
    (hWm.comp measurable_fst).aestronglyMeasurable (.of_forall fun p => by
      have h0 := mul_nonneg (hL0 p.1 p.2.1) (hL0 p.1 p.2.2)
      rw [Function.comp_apply, abs_of_nonneg (add_nonneg (hc0 _) (by positivity)), add_mul]
      refine (abs_sub _ _).trans (add_le_add (by simpa only [hL] using hc p.1.1 _ _) ?_)
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg h0]) hXi
    (by simpa only [hZ, Function.comp_apply] using hΨ (hWm.pow_const 2) hi)
  simp only [hZ, Function.comp_apply] at hfin
  rw [integral_prod _ (hΨ (hWm.pow_const 2) hi)] at hfin
  simp only [integral_const_mul, funext fun z => funext (hL z)] at hfin ⊢
  exact ⟨hfin.1, hfin.2.trans (mul_le_mul_of_nonneg_left hKb (integral_nonneg fun p =>
    mul_nonneg (sq_nonneg _) (twoSampleDensity_nonneg (fun _ _ => (hpos _ _).le) p)))⟩

end ProbabilityTheory
