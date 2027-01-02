/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelTwoSamples
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Bayes.ObservationExchange
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelDerivativeError
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelObservations
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapTerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPredictionOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelReplica
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The optimal error for the products of the entries of the signal

In a generalized linear model the signal `X` can be determined only up to its sign if the model is
symmetric. The matrix `X Xᵀ`, and more generally every even tensor power of `X`, does not see the
sign. This file computes the mean square error of the optimal estimator, which is the posterior
mean, of the tensor power of degree `k`. It is the difference of the moments of order `k` of the
normalized squared norm of the signal and of the overlap. If the replica-symmetric formula has only
one optimal overlap `q`, then the error tends to `ρ ^ k - q ^ k` for even `k`, where `ρ` is the
second moment of the prior.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.integral_sq_sub_integral_tilted_glm_eq`: the error of
  the optimal estimator of a function of the hidden variables.
* `ProbabilityTheory.IsRegularOutputChannel.sum_integral_sq_prod_sub_eq`: the error for the tensor
  power, for every size of the model.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_sum_integral_sq_prod_sub`: its limit.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_sum_integral_sq_mul_sub`: the limit of the error
  for the matrix `X Xᵀ`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Theorem 2 and Corollary 4.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

namespace IsRegularOutputChannel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}
  {C m M : Y → ℝ} (hf : IsRegularOutputChannel ν f C m M) {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {B : ℝ} (hB : ∀ᵐ x ∂μ, |x| ≤ B)
include hf hB

section Identity

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

omit hB [IsProbabilityMeasure μ] in
/-- For all hidden variables the likelihood is a probability density with respect to the product of
the reference laws of the observations and of the Gaussian parameters. -/
private theorem integral_glmProductLikelihood_glmStatistic_eq_one (φ c d σ : ℝ)
    (ξ : (ι → ℝ) × (κ → ℝ)) :
    ∫ z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ), glmProductLikelihood f z.1
      (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2)) ∂(Measure.pi fun _ => ν).prod γ = 1 := by
  have hm := measurable_glmProductLikelihood (κ := κ) hf.measurable_density
  have h0 (y : κ → Y) (u) : 0 < glmProductLikelihood f y u := by
    rw [glmProductLikelihood_def]
    exact mul_pos (Finset.prod_pos fun k _ => hf.density_pos _ _) (exp_pos _)
  have h1 (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) := integral_glmProductLikelihood_eq hf.integral_eq_one
    (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g))
  have h2 := integral_exp_glmStatistic_snd ξ.1 ξ.2 φ c d σ
  have hmz : Measurable fun z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) => glmProductLikelihood f z.1
      (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2)) := by
    simp only [Function.uncurry_def] at hm
    fun_prop
  have hi : Integrable (fun z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) => glmProductLikelihood f z.1
      (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) ((Measure.pi fun _ => ν).prod γ) := by
    refine (integrable_prod_iff' hmz.aestronglyMeasurable).2 ⟨.of_forall fun g =>
      .of_integral_ne_zero ((h1 g).trans_ne (exp_pos _).ne'), ?_⟩
    simp only [norm_of_nonneg (h0 _ _).le, h1]
    exact .of_integral_ne_zero (h2.trans_ne one_ne_zero)
  rw [integral_prod_symm _ hi]
  simp only [h1, h2]

/-- The error of the optimal estimator of a function of the hidden variables, in terms of the
density of two samples of their posterior law. -/
private theorem integrable_and_integral_sq_sub_integral_tilted_glm_eq (φ c d σ : ℝ)
    {g : (ι → ℝ) × (κ → ℝ) → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ᵐ ξ ∂𝒫, |g ξ| ≤ K) :
    Integrable (fun p => twoSampleDensity 𝒫 (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p •
          (g p.2.1 * g p.2.2)) (((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫)) ∧
    ∫ z, (g z.1.2 - ∫ ξ, g ξ ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))) ^ 2 ∂glmJointLaw ν f μ φ c d σ =
      ∫ ξ, g ξ ^ 2 ∂𝒫 - ∫ p, twoSampleDensity 𝒫 (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
        glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p •
          (g p.2.1 * g p.2.2)
        ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫) := by
  obtain ⟨L, hL⟩ : ∃ L : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) → (ι → ℝ) × (κ → ℝ) → ℝ, ∀ z ξ,
      L z ξ = glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2)) :=
    ⟨_, fun _ _ => rfl⟩
  have hL0 (z ξ) : 0 < L z ξ := by
    rw [hL, glmProductLikelihood_def]
    exact mul_pos (Finset.prod_pos fun k _ => hf.density_pos _ _) (exp_pos _)
  have hLm : Measurable (Function.uncurry L) := by
    have h := measurable_glmProductLikelihood (κ := κ) hf.measurable_density
    simp only [Function.uncurry_def, hL]
    fun_prop
  have hL1 (ξ) : ∫ z, L z ξ ∂(Measure.pi fun _ => ν).prod γ = 1 := by
    simp only [hL]
    exact hf.integral_glmProductLikelihood_glmStatistic_eq_one φ c d σ ξ
  have hfc (y : Y) := (hf.hasLogBoundedDerivs y).contDiff.continuous
  have hhc (y : κ → Y) : Continuous (glmProductLikelihood f y) := by
    rw [funext (glmProductLikelihood_def f y)]
    fun_prop
  have hi := integrable_twoSampleDensity_glmParam (ι := ι) hB
    (measurable_glmProductLikelihood (κ := κ) hf.measurable_density) hhc
    (fun y => Finset.prod_pos fun j _ => hf.lower_pos (y j))
    (glmProductLikelihood_mem_Icc hf.lower_pos hf.mem_Icc)
    (.fintype_prod fun _ => hf.integrable_upper) φ c d σ
  refine ⟨?_, ?_⟩
  · refine hi.mul_bdd (c := K * K) (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae hK), Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hK)] with p h1 h2
    exact norm_mul_le_of_le h1 h2
  have hT := measurePreserving_glmJointLaw (κ := κ) (ι := ι) (ν := ν) (μ := μ)
    hf.measurable_density φ c d σ
  have hL2 (z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y)) (ξ) :
      glmProductLikelihood f z.2 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)) =
        L (z.2, z.1.1) ξ := (hL (z.2, z.1.1) ξ).symm
  have hGm : StronglyMeasurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      (g z.1.2 - ∫ ξ, g ξ ∂Measure.tilted 𝒫 (fun ξ => log (L (z.2, z.1.1) ξ))) ^ 2 :=
    ((hg.comp (by fun_prop)).stronglyMeasurable.sub (stronglyMeasurable_integral_tilted_dep
      (by fun_prop) (hg.comp measurable_snd).stronglyMeasurable)).pow 2
  simp only [← hL] at hT
  simp only [hL2]
  rw [← hT.integral_comp_of_aestronglyMeasurable hGm.aestronglyMeasurable]
  rw [← funext fun z => funext (hL z)] at hi ⊢
  exact integral_sq_sub_integral_tilted_log_eq hLm hL0 hL1 hi hg hK


/-- **The error of the optimal estimator of a function of the hidden variables.** Let `g` be a
function of the hidden variables that is almost surely bounded by `K`. The mean square error of its
posterior mean is the second moment of `g` minus the mean of the product of `g` at the hidden
variables and at a sample of their posterior law. -/
theorem integral_sq_sub_integral_tilted_glm_eq (φ c d σ : ℝ) {g : (ι → ℝ) × (κ → ℝ) → ℝ}
    (hg : Measurable g) {K : ℝ} (hK : ∀ᵐ ξ ∂𝒫, |g ξ| ≤ K) :
    ∫ z, (g z.1.2 - ∫ ξ, g ξ ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
        (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))) ^ 2 ∂glmJointLaw ν f μ φ c d σ =
      ∫ ξ, g ξ ^ 2 ∂𝒫 - ∫ z, ∫ ξ, g z.1.2 * g ξ
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1)))) ∂glmJointLaw ν f μ φ c d σ := by
  obtain ⟨h1, h2⟩ := hf.integrable_and_integral_sq_sub_integral_tilted_glm_eq hB φ c d σ hg hK
  rw [h2, integral_integral_tilted_glmJointLaw_eq hf.measurable_density hf.density_pos φ c d σ
    (F := fun v => g v.1 * g v.2) (by fun_prop) h1]

/-- **The error of the optimal estimator of a tensor power of the signal**, for every size of the
model. The sum is over all products of `k` entries of the signal `X`. The normalized error is the
difference of the moments of order `k` of `n⁻¹ * ∑ i, X i ^ 2` and of the overlap. -/
theorem sum_integral_sq_prod_sub_eq (φ c d σ : ℝ) (k : ℕ) :
    ((Fintype.card ι : ℝ) ^ k)⁻¹ * ∑ a : Fin k → ι,
      ∫ z, (∏ r, z.1.2.1 (a r) - ∫ ξ : (ι → ℝ) × (κ → ℝ), ∏ r, ξ.1 (a r)
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.1.1))))) ^ 2 ∂glmJointLaw ν f μ φ c d σ =
      ∫ x : ι → ℝ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) ^ k ∂Measure.pi (fun _ => μ) -
        ∫ x, x ^ k ∂glmOverlapLaw κ ι μ ν f φ c d σ := by
  have hg (a : Fin k → ι) : Measurable fun ξ : (ι → ℝ) × (κ → ℝ) => ∏ r, ξ.1 (a r) := by fun_prop
  have hK (a : Fin k → ι) : ∀ᵐ ξ : (ι → ℝ) × (κ → ℝ) ∂𝒫, |∏ r, ξ.1 (a r)| ≤ B ^ k :=
    (ae_forall_abs_eval_fst_le hB).mono fun ξ hξ => by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hξ (a r)).trans_eq (by simp)
  have key (a : Fin k → ι) :=
    hf.integrable_and_integral_sq_sub_integral_tilted_glm_eq hB φ c d σ (hg a) (hK a)
  have hsq (a : Fin k → ι) : Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) => (∏ r, ξ.1 (a r)) ^ 2) 𝒫 :=
    TauCeti.integrable_pow_of_ae_norm_le (hg a).aestronglyMeasurable (hK a) 2
  have h1 (ξ : (ι → ℝ) × (κ → ℝ)) :
      ∑ a : Fin k → ι, (∏ r, ξ.1 (a r)) ^ 2 = (∑ i, ξ.1 i ^ 2) ^ k := by
    simp only [Fintype.sum_pow, Finset.prod_pow]
  have h2 (v : ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ))) :
      ∑ a : Fin k → ι, (∏ r, v.1.1 (a r)) * ∏ r, v.2.1 (a r) = (∑ i, v.1.1 i * v.2.1 i) ^ k := by
    simp only [Fintype.sum_pow, Finset.prod_mul_distrib]
  have hD := integrable_finsetSum Finset.univ fun a _ => (key a).1
  simp only [← Finset.smul_sum, h2] at hD
  have := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ) (ι := ι)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one φ c d σ
  rw [integral_glmOverlapLaw hf.measurable_density hf.density_pos (by fun_prop)
    (TauCeti.integrable_pow_of_ae_abs_le (ae_abs_le_glmOverlapLaw hB φ c d σ) k)]
  simp only [fun a => (key a).2, mul_pow, integral_const_mul, inv_pow]
  rw [integral_integral_tilted_glmJointLaw_eq hf.measurable_density hf.density_pos φ c d σ
    (F := fun v => (∑ i, v.1.1 i * v.2.1 i) ^ k) (by fun_prop) hD]
  rw [← mul_sub, Finset.sum_sub_distrib, ← integral_finsetSum _ fun a _ => hsq a,
    ← integral_finsetSum _ fun a _ => (key a).1]
  simp only [← Finset.smul_sum, h1, h2]
  rw [integral_prod_fun_fst_of_isProbabilityMeasure _ _ fun x : ι → ℝ => (∑ i, x i ^ 2) ^ k]

end Identity

/-- **The optimal error for a tensor power of even degree.** Let the prior be bounded, let the
number of unknowns tend to infinity, and let the number of observations per unknown tend to `α > 0`.
Suppose that `q` is the only optimal overlap of the replica-symmetric formula, and that the channel
is informative: the laws of the observation are different for some two inputs `s₁` and `s₂`. For
even `k`, the normalized mean square error of the posterior mean of the products of `k` entries of
the signal tends to `ρ ^ k - q ^ k`, where `ρ` is the second moment of the prior. -/
theorem tendsto_sum_integral_sq_prod_sub {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q) {s₁ s₂ : ℝ}
    (hs : ¬ (fun y => f y s₁) =ᵐ[ν] fun y => f y s₂) {k : ℕ} (hk : Even k) :
    Tendsto (fun i => ((Fintype.card (ι i) : ℝ) ^ k)⁻¹ * ∑ a : Fin k → ι i,
      ∫ z, (∏ r, z.1.2.1 (a r) - ∫ ξ : (ι i → ℝ) × (κ i → ℝ), ∏ r, ξ.1 (a r)
        ∂((Measure.pi fun _ : ι i => μ).prod (Measure.pi fun _ : κ i => gaussianReal 0 1)).tilted
          (fun ξ => log (glmProductLikelihood f z.2
            (glmStatistic ξ.1 ξ.2 (glmParam (√(Fintype.card (ι i)))⁻¹ 0 0 0 z.1.1))))) ^ 2
        ∂glmJointLaw ν f μ (√(Fintype.card (ι i)))⁻¹ 0 0 0) l
      (𝓝 ((∫ x, x ^ 2 ∂μ) ^ k - q ^ k)) := by
  simp only [hf.sum_integral_sq_prod_sub_eq hB]
  have hP (i : T) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 0 0
  refine .sub ?_ ?_
  · refine tendsto_integral_comp_of_tendsto_measureReal_le_dist
      (fun i => Measure.pi fun _ : ι i => μ) (g := fun t : ℝ => t ^ k) (C := (B ^ 2) ^ k)
      (by fun_prop) (fun i => (((Finset.measurable_fun_sum _ fun j _ =>
        (measurable_pi_apply j).pow_const 2).const_mul _).pow_const k).aestronglyMeasurable)
      (.of_forall fun i => ?_) fun ε hε => ?_
    · have h : ∀ᵐ x ∂Measure.pi fun _ : ι i => μ, ∀ j, |x j| ≤ B := ae_all_iff.2 fun j =>
        (Measure.quasiMeasurePreserving_eval (fun _ : ι i => μ) j).ae hB
      filter_upwards [h] with x hx
      have h0 : 0 ≤ (Fintype.card (ι i) : ℝ)⁻¹ * ∑ j, x j ^ 2 := by positivity
      rw [norm_pow, norm_of_nonneg h0]
      refine pow_le_pow_left₀ h0 (inv_mul_le_of_le_mul₀ (by positivity) (by positivity) ?_) k
      refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun j _ => ?_).trans_eq (by simp)
      exact sq_le_sq' (abs_le.1 (hx j)).1 (abs_le.1 (hx j)).2
    · have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hcard).atTop_mul_const
        (sq_pos_of_pos hε)
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_)
        (h.const_div_atTop Var[fun x => x ^ 2; μ])
      have h1 := measureReal_le_abs_inv_card_mul_sum_mul_self_sub_le (ι := ι i) hB hε
      simpa only [← sq, dist_eq, Function.comp_apply] using h1
  · have h := tendsto_integral_comp_of_tendsto_measureReal_le_dist
      (fun i => glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0) (X := fun _ => abs)
      (g := fun t : ℝ => t ^ k) (C := (B ^ 2) ^ k) (a := q) (by fun_prop)
      (fun i => by fun_prop) (.of_forall fun i => ?_) fun ε hε =>
        hf.tendsto_measureReal_le_abs_abs_sub_glmOverlapLaw hB hα hlim hcard hq hs hε
    · simpa only [hk.pow_abs] using h
    · filter_upwards [ae_abs_le_glmOverlapLaw (ν := ν) (f := f) (κ := κ i) (ι := ι i) hB
        (√(Fintype.card (ι i)))⁻¹ 0 0 0] with x hx
      rw [norm_pow, norm_eq_abs, abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx k

/-- **The optimal error for the matrix `X Xᵀ`.** Under the hypotheses of
`ProbabilityTheory.IsRegularOutputChannel.tendsto_sum_integral_sq_prod_sub`, the mean square error
per entry of the posterior mean of the matrix `X Xᵀ`, where `X` is the signal, tends to
`ρ ^ 2 - q ^ 2`. -/
theorem tendsto_sum_integral_sq_mul_sub {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q) {s₁ s₂ : ℝ}
    (hs : ¬ (fun y => f y s₁) =ᵐ[ν] fun y => f y s₂) :
    Tendsto (fun i => ((Fintype.card (ι i) : ℝ) ^ 2)⁻¹ * ∑ a : ι i × ι i,
      ∫ z, (z.1.2.1 a.1 * z.1.2.1 a.2 - ∫ ξ : (ι i → ℝ) × (κ i → ℝ), ξ.1 a.1 * ξ.1 a.2
        ∂((Measure.pi fun _ : ι i => μ).prod (Measure.pi fun _ : κ i => gaussianReal 0 1)).tilted
          (fun ξ => log (glmProductLikelihood f z.2
            (glmStatistic ξ.1 ξ.2 (glmParam (√(Fintype.card (ι i)))⁻¹ 0 0 0 z.1.1))))) ^ 2
        ∂glmJointLaw ν f μ (√(Fintype.card (ι i)))⁻¹ 0 0 0) l
      (𝓝 ((∫ x, x ^ 2 ∂μ) ^ 2 - q ^ 2)) := by
  refine (hf.tendsto_sum_integral_sq_prod_sub hB hα hlim hcard hq hs even_two).congr fun i => ?_
  congr 1
  refine Fintype.sum_equiv (finTwoArrowEquiv (ι i)) _ _ fun a => ?_
  simp only [Fin.prod_univ_two]
  rfl

end IsRegularOutputChannel

end ProbabilityTheory
