/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SquareDiv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelObservations
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPath

/-!
# The mean overlap of an interpolating generalized linear model

The mean overlap of two samples of the posterior law is the slope of the path in the adaptive
interpolation. So it has to be measurable, between zero and the second moment of the prior, and
nondecreasing in the variance `c ^ 2` of the known part of the noise and in the strength `d ^ 2` of
the side channel, if the total variance of the noise is fixed.

For the monotonicity, the observed parameters with less information are a part of the observed
parameters with more information. If the rest is averaged out, then the likelihood with more
information becomes the likelihood with less information
(`ProbabilityTheory.integral_mul_comp_glmStatistic_eq_integral`). The overlap is a mean of
`U ^ 2 / Z`, and this function is convex. Nothing is assumed about the derivatives of the
likelihood.

## Main declarations

* `ProbabilityTheory.glmOverlapIntegrand`: the overlap for fixed observations and parameters, times
  the partition function.
* `ProbabilityTheory.integral_mul_comp_glmStatistic_eq_integral`: averaging out a part of the
  observation.
* `ProbabilityTheory.integral_sq_div_integral_pi_gaussianReal_le`: the mean of `U ^ 2 / V` decreases
  if an independent Gaussian part is averaged out.
* `ProbabilityTheory.continuous_integral_integral_glmOverlapIntegrand`,
  `ProbabilityTheory.integral_integral_glmOverlapIntegrand_mono`,
  `ProbabilityTheory.integral_integral_glmOverlapIntegrand_mem_Icc`: the mean overlap is continuous
  and nondecreasing, and it lies between zero and the second moment of the prior.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Proposition 6.
-/

public section

open MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The mean overlap of two samples of the posterior law of the signal, times the partition
function: `(1 / n) * ∑ i, (∫ x i * h) ^ 2 / Z` for the likelihood `h` of the statistics. Its mean
over the observations with the reference law is the mean overlap. -/
noncomputable def glmOverlapIntegrand (μ : Measure ℝ) (h : (κ → ℝ) × ℝ → ℝ)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p)
    ∂Measure.prod (Measure.pi fun _ => μ)
    (Measure.pi fun _ => gaussianReal 0 1)) ^ 2 /
    glmPartition μ h p

theorem glmOverlapIntegrand_def (μ : Measure ℝ) (h : (κ → ℝ) × ℝ → ℝ)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : glmOverlapIntegrand μ h p =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p)
    ∂Measure.prod (Measure.pi fun _ => μ)
    (Measure.pi fun _ => gaussianReal 0 1)) ^ 2 /
        glmPartition μ h p := (rfl)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {B m M : ℝ} {h : (κ → ℝ) × ℝ → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

local notation "γ[" J "]" => Measure.pi fun _ : J => gaussianReal 0 1

/-- The Gaussian variables of the noise and of the side channel are independent. -/
private theorem measurePreserving_noise_side :
    MeasurePreserving (fun g : (κ × ι) ⊕ κ ⊕ ι → ℝ =>
      ((fun k => g (.inr (.inl k))), fun i => g (.inr (.inr i))))
      γ[(κ × ι) ⊕ κ ⊕ ι] (γ[κ].prod γ[ι]) :=
  ((measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ ι => ℝ) fun _ => gaussianReal 0 1).comp
    measurePreserving_snd).comp (measurePreserving_sumPiEquivProdPi
      (X := fun _ : (κ × ι) ⊕ κ ⊕ ι => ℝ) fun _ => gaussianReal 0 1)

/-- The average over the Gaussian variables for a fixed signal: the variances of the two parts of
the noise add up, and the likelihood of the side channel averages to the likelihood of a weaker
side channel. -/
private theorem integral_integral_comp_glmStatistic_eq (hhm : Measurable h)
    (hM : ∀ s, |h (s, 0)| ≤ M) (hs : ∀ u, h u = h (u.1, 0) * exp u.2) {σ σ' b b' e e' : ℝ}
    (hσ : σ ^ 2 = e ^ 2 + σ' ^ 2) (hb : b' = b + e' ^ 2) (x : ι → ℝ)
    (y : (κ × ι) ⊕ κ ⊕ ι → ℝ) :
    ∫ w, ∫ η, h (glmStatistic x w ((σ', b'), fun j =>
        y j + Sum.elim (fun _ => 0) (Sum.elim (fun _ => e) fun _ => e') j * η j))
          ∂γ[(κ × ι) ⊕ κ ⊕ ι] ∂γ[κ] =
      ∫ w, h (glmStatistic x w ((σ, b), y)) ∂γ[κ] := by
  set s : κ → ℝ := fun k => ∑ i, y (.inl (k, i)) * x i + y (.inr (.inl k)) with hsdef
  set S : ℝ := ∑ i, y (.inr (.inr i)) * x i - b * (∑ i, x i ^ 2) / 2 with hS
  set H : (κ → ℝ) → ℝ := fun r => h (s + r, 0) with hH
  have hHm : Measurable H := hhm.comp (by fun_prop)
  have h1 (w : κ → ℝ) : h (glmStatistic x w ((σ, b), y)) =
      H (fun k => σ * w k) * exp S := by
    rw [glmStatistic_apply, hs]
    rfl
  have h2 (w : κ → ℝ) (η : (κ × ι) ⊕ κ ⊕ ι → ℝ) : h (glmStatistic x w ((σ', b'), fun j =>
      y j + Sum.elim (fun _ => 0) (Sum.elim (fun _ => e) fun _ => e') j * η j)) =
      H (fun k => e * η (.inr (.inl k)) + σ' * w k) *
        (exp (S - e' ^ 2 * (∑ i, x i ^ 2) / 2) * exp (∑ i, e' * x i * η (.inr (.inr i)))) := by
    rw [glmStatistic_apply, hs, ← exp_add, hH]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, add_zero]
    congr 2
    · refine Prod.ext (funext fun k => ?_) rfl
      simp only [hsdef, Pi.add_apply]
      ring
    · simp only [hS, hb, add_mul, Finset.sum_add_distrib, mul_right_comm e']
      ring
  have h3 (w : κ → ℝ) : ∫ η, h (glmStatistic x w ((σ', b'), fun j =>
      y j + Sum.elim (fun _ => 0) (Sum.elim (fun _ => e) fun _ => e') j * η j))
        ∂γ[(κ × ι) ⊕ κ ⊕ ι] = (∫ v, H (fun k => e * v k + σ' * w k) ∂γ[κ]) * exp S := by
    have h4 : Measurable fun q : (κ → ℝ) × (ι → ℝ) => H (fun k => e * q.1 k + σ' * w k) *
        (exp (S - e' ^ 2 * (∑ i, x i ^ 2) / 2) * exp (∑ i, e' * x i * q.2 i)) :=
      (hHm.comp (f := fun q : (κ → ℝ) × (ι → ℝ) => fun k => e * q.1 k + σ' * w k)
        (by fun_prop)).mul (by fun_prop)
    simp only [h2]
    rw [(measurePreserving_noise_side (κ := κ) (ι := ι)).integral_comp_of_aestronglyMeasurable
      h4.aestronglyMeasurable, integral_prod_mul (fun v : κ → ℝ => H fun k => e * v k + σ' * w k)
        (fun z : ι → ℝ => exp (S - e' ^ 2 * (∑ i, x i ^ 2) / 2) * exp (∑ i, e' * x i * z i))]
    rw [integral_const_mul, integral_exp_sum_mul_gaussianReal, ← exp_add]
    congr 2
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  simp only [h1, h3]
  rw [integral_mul_const, integral_mul_const]
  congr 1
  have h5 := map_mul_add_mul_prod_pi_gaussianReal (ι := κ) (a := fun _ => σ') (b := fun _ => e)
    (c := fun _ => σ) fun _ => by rw [hσ, add_comm]
  have h6 : Integrable (fun p : (κ → ℝ) × (κ → ℝ) => H fun k => e * p.2 k + σ' * p.1 k)
      (γ[κ].prod γ[κ]) := .of_bound (hHm.comp (f := fun p : (κ → ℝ) × (κ → ℝ) => fun k =>
        e * p.2 k + σ' * p.1 k) (by fun_prop)).aestronglyMeasurable M (.of_forall fun p => hM _)
  rw [← integral_prod (f := fun p : (κ → ℝ) × (κ → ℝ) => H fun k => e * p.2 k + σ' * p.1 k) h6,
    ← integral_map (φ := fun (w : κ → ℝ) k => σ * w k)
      (Measurable.aemeasurable (by fun_prop)) hHm.aestronglyMeasurable,
    ← h5, integral_map (by fun_prop) hHm.aestronglyMeasurable]
  simp only [add_comm]

/-- **Averaging out a part of the observation.** The mean of `v x` times the likelihood does not
change if a part of the hidden noise with the standard deviation `e` and a part of the side channel
with the standard deviation `e'` are first added to the observed parameters and then averaged. -/
theorem integral_mul_comp_glmStatistic_eq_integral (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h)
    (hM0 : 0 ≤ M) (hM : ∀ u, |h u| ≤ M * exp u.2) (hs : ∀ u, h u = h (u.1, 0) * exp u.2)
    {v : (ι → ℝ) → ℝ} {K : ℝ} (hv : AEStronglyMeasurable v (Measure.pi fun _ => μ))
    (hvK : ∀ᵐ x ∂Measure.pi fun _ : ι => μ, ‖v x‖ ≤ K) {σ σ' b b' e e' : ℝ}
    (hσ : σ ^ 2 = e ^ 2 + σ' ^ 2) (hb : b' = b + e' ^ 2) (y : (κ × ι) ⊕ κ ⊕ ι → ℝ) :
    ∫ ξ, v ξ.1 * h (glmStatistic ξ.1 ξ.2 ((σ, b), y)) ∂𝒫 =
      ∫ η, (∫ ξ, v ξ.1 * h (glmStatistic ξ.1 ξ.2 ((σ', b'), fun j =>
        y j + Sum.elim (fun _ => 0) (Sum.elim (fun _ => e) fun _ => e') j * η j)) ∂𝒫)
          ∂γ[(κ × ι) ⊕ κ ⊕ ι] := by
  have hvm : AEStronglyMeasurable (fun ξ : (ι → ℝ) × (κ → ℝ) => v ξ.1) 𝒫 := hv.comp_fst
  have hvb : ∀ᵐ ξ ∂𝒫, ‖v ξ.1‖ ≤ K := Measure.quasiMeasurePreserving_fst.ae hvK
  have hi : Integrable (fun q : ((ι → ℝ) × (κ → ℝ)) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      v q.1.1 * h (glmStatistic q.1.1 q.1.2 ((σ', b'), fun j =>
        y j + Sum.elim (fun _ => 0) (Sum.elim (fun _ => e) fun _ => e') j * q.2 j)))
      (Measure.prod 𝒫 γ[(κ × ι) ⊕ κ ⊕ ι]) := by
    refine ((integrable_const (1 : ℝ)).mul_prod ((integrable_exp_sum_mul_abs_pi_stdGaussian
      (ι := (κ × ι) ⊕ κ ⊕ ι) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ =>
        B * |e'|))).const_mul (K * (M * exp (glmSideBound B ((σ', b'), y)))))).mono' ?_ ?_
    · refine (hv.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.comp
        Measure.quasiMeasurePreserving_fst)).mul (Measurable.aestronglyMeasurable
          (hhc.measurable.comp ?_))
      simp only [glmStatistic_apply]
      fun_prop
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hvb,
        Measure.quasiMeasurePreserving_fst.ae (ae_forall_abs_eval_fst_le hB)] with q h1 h2
      have hB0 (i : ι) : 0 ≤ B := (abs_nonneg _).trans (h2 i)
      rw [norm_mul]
      simp only [one_mul, mul_assoc, ← exp_add]
      refine mul_le_mul h1 ((hM _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2
        ((le_abs_self _).trans ((abs_glmStatistic_snd_le h2 _ _).trans ?_))) hM0))
          (norm_nonneg _) ((norm_nonneg _).trans h1)
      simp only [glmSideBound_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, zero_add, mul_assoc B, ← Finset.mul_sum]
      have h3 : ∑ i, |y (.inr (.inr i)) + e' * q.2 (.inr (.inr i))| ≤
          ∑ i, |y (.inr (.inr i))| + |e'| * ∑ i, |q.2 (.inr (.inr i))| := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans_eq (by rw [abs_mul])
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
      · simp
      · linarith [mul_le_mul_of_nonneg_left h3 (hB0 i)]
  have hj (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
      Integrable (fun ξ => v ξ.1 * h (glmStatistic ξ.1 ξ.2 p)) 𝒫 := by
    refine Integrable.bdd_mul (.of_bound (C := M * exp (glmSideBound B p)) (hhc.comp
      (continuous_clm_apply.1 continuous_glmStatistic p)).aestronglyMeasurable ?_) hvm hvb
    filter_upwards [ae_forall_abs_eval_fst_le hB] with ξ h1
    exact (hM _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ((le_abs_self _).trans
      (abs_glmStatistic_snd_le h1 _ _))) hM0)
  rw [← integral_integral_swap hi, integral_prod _ (hj _), integral_prod _ hi.integral_prod_left]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [integral_const_mul]
  rw [integral_integral_comp_glmStatistic_eq (M := M) hhc.measurable
    (fun s => by simpa using hM (s, 0)) hs hσ hb]

/-- The posterior means of the coordinates of the signal are bounded by `B`. -/
private theorem abs_integral_mul_comp_glmStatistic_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2))
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (i : ι) :
    |∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫| ≤ B * glmPartition μ h p := by
  rw [glmPartition_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (G := ℝ)
    ((integrable_comp_glmStatistic hB hhc hm hM hh p).const_mul B)
    ((ae_forall_abs_eval_fst_le hB).mono fun ξ hξ => ?_)
  rw [norm_mul, norm_of_nonneg ((mul_nonneg hm (exp_pos _).le).trans (hh _).1)]
  exact mul_le_mul_of_nonneg_right (hξ i) ((mul_nonneg hm (exp_pos _).le).trans (hh _).1)

/-- One term of the overlap is between zero and `B ^ 2` times the partition function. -/
private theorem sq_div_glmPartition_mem_Icc (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2))
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (i : ι) :
    (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫) ^ 2 / glmPartition μ h p ∈
      Icc 0 (B ^ 2 * glmPartition μ h p) := by
  have hZ : 0 ≤ glmPartition μ h p :=
    (mul_nonneg hm (exp_pos _).le).trans (glmPartition_mem_Icc hB hhc hm hM hh p).1
  refine ⟨by positivity, div_le_of_le_mul₀ hZ (by positivity) ?_⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _)
    (abs_integral_mul_comp_glmStatistic_le hB hhc hm hM hh p i) 2).trans_eq (by ring)

/-- The overlap is at most `B ^ 2` times the partition function. -/
theorem glmOverlapIntegrand_mem_Icc (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2))
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmOverlapIntegrand μ h p ∈ Icc 0 (B ^ 2 * glmPartition μ h p) := by
  have h1 := sq_div_glmPartition_mem_Icc hB hhc hm hM hh p
  have hZ : 0 ≤ glmPartition μ h p :=
    (mul_nonneg hm (exp_pos _).le).trans (glmPartition_mem_Icc hB hhc hm hM hh p).1
  rw [glmOverlapIntegrand_def]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (h1 i).1), ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun i _ => (h1 i).2)
    (by positivity)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) inv_mul_le_one

/-- One term of the overlap is a continuous function of the parameters. -/
private theorem continuous_sq_div_glmPartition (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h)
    (hm : 0 < m) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (i : ι) :
    Continuous fun p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫) ^ 2 / glmPartition μ h p := by
  have hM := nonneg_of_mem_Icc_mul_exp hm hh
  have hhb (u : (κ → ℝ) × ℝ) : |h u| ≤ M * exp u.2 := by
    rw [abs_of_pos ((mul_pos hm (exp_pos _)).trans_le (hh u).1)]
    exact (hh u).2
  refine ((continuous_integral_mul_comp_glmStatistic hB (by fun_prop)
    ((ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i) hhc hM hhb).pow 2).div₀
      (continuous_glmPartition hB hhc hm hh) fun p => ?_
  exact ((mul_pos hm (exp_pos _)).trans_le (glmPartition_mem_Icc hB hhc hm.le hM hh p).1).ne'

/-- The overlap for fixed observations is a continuous function of the parameters. -/
theorem continuous_glmOverlapIntegrand (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h) (hm : 0 < m)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) :
    Continuous (glmOverlapIntegrand (κ := κ) (ι := ι) μ h) := by
  rw [funext (glmOverlapIntegrand_def (κ := κ) (ι := ι) μ h)]
  exact continuous_const.mul
    (continuous_finsetSum _ fun i _ => continuous_sq_div_glmPartition hB hhc hm hh i)

/-- The partition function is integrable over the Gaussian parameters. -/
theorem integrable_glmPartition_glmParam (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h) (hm : 0 < m)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (φ c d σ : ℝ) :
    Integrable (fun g : (κ × ι) ⊕ κ ⊕ ι → ℝ => glmPartition μ h (glmParam φ c d σ g))
      γ[(κ × ι) ⊕ κ ⊕ ι] := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hM := nonneg_of_mem_Icc_mul_exp hm hh
  obtain ⟨E, hE, hle⟩ := exists_integrable_exp_glmSideBound_le (κ := κ) (ι := ι) hB0 |d|
  refine (hE.const_mul M).mono' ((continuous_glmPartition hB hhc hm hh).comp
    (continuous_glmParam.comp (.prodMk_right (φ, c, d, σ)))).aestronglyMeasurable
      (.of_forall fun g => ?_)
  have h1 := glmPartition_mem_Icc hB hhc hm.le hM hh (glmParam φ c d σ g)
  have h2 := abs_glmParam_side_le (le_refl |d|) φ c σ g
  have h3 := glmSideBound_nonneg hB0 (glmParam φ c d σ g)
  rw [norm_of_nonneg ((mul_pos hm (exp_pos _)).le.trans h1.1)]
  refine h1.2.trans (mul_le_mul_of_nonneg_left ((exp_le_exp.2 ?_).trans (hle g _ h2.1 h2.2)) hM)
  linarith

/-- One term of the overlap is integrable over the Gaussian parameters. -/
private theorem integrable_sq_div_glmPartition (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h)
    (hm : 0 < m) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (φ c d σ : ℝ) (i : ι) :
    Integrable (fun g : (κ × ι) ⊕ κ ⊕ ι → ℝ =>
      (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g)) ∂𝒫) ^ 2 /
        glmPartition μ h (glmParam φ c d σ g)) γ[(κ × ι) ⊕ κ ⊕ ι] := by
  have h1 := sq_div_glmPartition_mem_Icc (κ := κ) (ι := ι) hB hhc hm.le
    (nonneg_of_mem_Icc_mul_exp hm hh) hh
  refine ((integrable_glmPartition_glmParam hB hhc hm hh φ c d σ).const_mul (B ^ 2)).mono'
    ((continuous_sq_div_glmPartition hB hhc hm hh i).comp
      (continuous_glmParam.comp (.prodMk_right (φ, c, d, σ)))).aestronglyMeasurable
        (.of_forall fun g => ?_)
  rw [norm_of_nonneg (h1 _ i).1]
  exact (h1 _ i).2

/-- **Averaging out an independent Gaussian part decreases the mean of `U ^ 2 / V`.** The standard
deviations `a`, `b` and `c` of the coordinates satisfy `c ^ 2 = a ^ 2 + b ^ 2`. -/
theorem integral_sq_div_integral_pi_gaussianReal_le {J : Type*} [Fintype J] {a b c : J → ℝ}
    (habc : ∀ j, c j ^ 2 = a j ^ 2 + b j ^ 2) {U V : (J → ℝ) → ℝ} (hU : Measurable U)
    (hV : Measurable V) (hV0 : ∀ y, 0 < V y) (hVi : Integrable (fun g => V fun j => c j * g j) γ[J])
    (hi : Integrable (fun g => U (fun j => c j * g j) ^ 2 / V fun j => c j * g j) γ[J]) :
    ∫ g, (∫ η, U (fun j => a j * g j + b j * η j) ∂γ[J]) ^ 2 /
        ∫ η, V (fun j => a j * g j + b j * η j) ∂γ[J] ∂γ[J] ≤
      ∫ g, U (fun j => c j * g j) ^ 2 / V (fun j => c j * g j) ∂γ[J] := by
  have hmap := map_mul_add_mul_prod_pi_gaussianReal habc
  have hT : Measurable fun (p : (J → ℝ) × (J → ℝ)) j => a j * p.1 j + b j * p.2 j := by fun_prop
  have hc : Measurable fun (g : J → ℝ) j => c j * g j := by fun_prop
  have hq : Measurable fun y => U y ^ 2 / V y := (hU.pow_const 2).div hV
  have h1 {W : (J → ℝ) → ℝ} (hW : Measurable W)
      (h : Integrable (fun g => W fun j => c j * g j) γ[J]) :
      Integrable (fun p : (J → ℝ) × (J → ℝ) => W fun j => a j * p.1 j + b j * p.2 j)
        (γ[J].prod γ[J]) :=
    (integrable_map_measure hW.aestronglyMeasurable hT.aemeasurable).1
      (hmap ▸ (integrable_map_measure hW.aestronglyMeasurable hc.aemeasurable).2 h)
  have h2 := integral_norm_sq_integral_div_integral_le (.of_forall fun p => hV0 _) (h1 hV hVi)
    (hU.comp hT).aestronglyMeasurable
    (by simpa only [Function.comp_apply, norm_eq_abs, sq_abs] using h1 hq hi)
  simp only [Function.comp_apply, norm_eq_abs, sq_abs] at h2
  refine h2.trans_eq ?_
  rw [← integral_map (φ := fun (p : (J → ℝ) × (J → ℝ)) j => a j * p.1 j + b j * p.2 j)
    hT.aemeasurable hq.aestronglyMeasurable, hmap, integral_map hc.aemeasurable
      hq.aestronglyMeasurable]

/-- One term of the overlap increases with the information. -/
private theorem integral_sq_div_glmPartition_mono (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h)
    (hm : 0 < m) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2))
    (hs : ∀ u, h u = h (u.1, 0) * exp u.2) {φ c d σ c' d' σ' : ℝ} (hc : c ^ 2 ≤ c' ^ 2)
    (hd : d ^ 2 ≤ d' ^ 2) (hσ : c ^ 2 + σ ^ 2 = c' ^ 2 + σ' ^ 2) (i : ι) :
    ∫ g, (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g)) ∂𝒫) ^ 2 /
        glmPartition μ h (glmParam φ c d σ g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] ≤
      ∫ g, (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 (glmParam φ c' d' σ' g)) ∂𝒫) ^ 2 /
        glmPartition μ h (glmParam φ c' d' σ' g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] := by
  have hM := nonneg_of_mem_Icc_mul_exp hm hh
  have hhb (u : (κ → ℝ) × ℝ) : |h u| ≤ M * exp u.2 := by
    rw [abs_of_pos ((mul_pos hm (exp_pos _)).trans_le (hh u).1)]
    exact (hh u).2
  have he : √(c' ^ 2 - c ^ 2) ^ 2 = c' ^ 2 - c ^ 2 := sq_sqrt (sub_nonneg.2 hc)
  have he' : √(d' ^ 2 - d ^ 2) ^ 2 = d' ^ 2 - d ^ 2 := sq_sqrt (sub_nonneg.2 hd)
  set e := √(c' ^ 2 - c ^ 2)
  set e' := √(d' ^ 2 - d ^ 2)
  obtain ⟨U, hU⟩ : ∃ U : ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ, ∀ y, U y =
      ∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 ((σ', d' ^ 2), y)) ∂𝒫 := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ, ∀ y, V y =
      glmPartition μ h ((σ', d' ^ 2), y) := ⟨_, fun _ => rfl⟩
  have hUc : Continuous U := by
    rw [funext hU]
    exact (continuous_integral_mul_comp_glmStatistic hB (v := fun ξ => ξ.1 i) (by fun_prop)
      ((ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i) hhc hM hhb).comp
        (.prodMk_right ((σ', d' ^ 2) : ℝ × ℝ))
  have hVc : Continuous V := by
    rw [funext hV]
    exact (continuous_glmPartition hB hhc hm hh).comp (.prodMk_right ((σ', d' ^ 2) : ℝ × ℝ))
  have hV0 (y) : 0 < V y := by
    rw [hV]
    exact (mul_pos hm (exp_pos _)).trans_le (glmPartition_mem_Icc hB hhc hm.le hM hh _).1
  -- the parameters with more information are the sum of two independent parts
  have h := integral_sq_div_integral_pi_gaussianReal_le (J := (κ × ι) ⊕ κ ⊕ ι)
    (a := Sum.elim (fun _ => φ) (Sum.elim (fun _ => c) fun _ => d))
    (b := Sum.elim (fun _ => 0) (Sum.elim (fun _ => e) fun _ => e'))
    (c := Sum.elim (fun _ => φ) (Sum.elim (fun _ => c') fun _ => d')) (by
      rintro (j | j | j) <;> simp [he, he']) hUc.measurable hVc.measurable hV0
    (by simpa only [hV, ← glmParam_def] using
      integrable_glmPartition_glmParam hB hhc hm hh φ c' d' σ')
    (by simpa only [hU, hV, ← glmParam_def] using
      integrable_sq_div_glmPartition hB hhc hm hh φ c' d' σ' i)
  have hxB : ∀ᵐ x ∂Measure.pi fun _ : ι => μ, ‖x i‖ ≤ B :=
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) i).ae hB
  have h1 := fun y => integral_mul_comp_glmStatistic_eq_integral (κ := κ) (ι := ι) hB hhc hM hhb hs
    (v := fun x => x i) (measurable_pi_apply i).aestronglyMeasurable hxB
    (σ := σ) (σ' := σ') (e := e) (e' := e') (by linarith) (b := d ^ 2) (b' := d' ^ 2)
    (by linarith) y
  have h2 := fun y => integral_mul_comp_glmStatistic_eq_integral (κ := κ) (ι := ι) hB hhc hM hhb hs
    (v := fun _ => 1) (K := 1) (by fun_prop) (by simp)
    (σ := σ) (σ' := σ') (e := e) (e' := e') (by linarith) (b := d ^ 2) (b' := d' ^ 2)
    (by linarith) y
  simp only [one_mul, ← glmPartition_def, ← hU, ← hV] at h1 h2
  simp only [← h1, ← h2] at h
  simpa only [hU, hV, ← glmParam_def] using h

/-- **The overlap increases with the information.** For fixed observations, the mean over the
Gaussian parameters is nondecreasing if a part of the hidden noise becomes known, and if the side
channel becomes stronger. -/
theorem integral_glmOverlapIntegrand_mono (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h) (hm : 0 < m)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (hs : ∀ u, h u = h (u.1, 0) * exp u.2)
    {φ c d σ c' d' σ' : ℝ} (hc : c ^ 2 ≤ c' ^ 2) (hd : d ^ 2 ≤ d' ^ 2)
    (hσ : c ^ 2 + σ ^ 2 = c' ^ 2 + σ' ^ 2) :
    ∫ g, glmOverlapIntegrand μ h (glmParam φ c d σ g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] ≤
      ∫ g, glmOverlapIntegrand μ h (glmParam φ c' d' σ' g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] := by
  simp only [glmOverlapIntegrand_def, integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_sq_div_glmPartition hB hhc hm hh φ c d σ i,
    integral_finsetSum _ fun i _ => integrable_sq_div_glmPartition hB hhc hm hh φ c' d' σ' i]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    integral_sq_div_glmPartition_mono hB hhc hm hh hs hc hd hσ i) (by positivity)

/-- The mean square of the coordinates of the signal is integrable, and its mean is at most the
second moment of the prior. Equality holds if there is at least one coordinate. -/
private theorem integrable_and_integral_mean_sq_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) :
    Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2) 𝒫 ∧
      ∫ ξ : (ι → ℝ) × (κ → ℝ), (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2 ∂𝒫 ≤ ∫ x, x ^ 2 ∂μ := by
  have h1 (i : ι) : Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) => ξ.1 i ^ 2) 𝒫 :=
    .of_bound (by fun_prop) (B ^ 2) ((ae_forall_abs_eval_fst_le hB).mono fun ξ h => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  have h2 (i : ι) : ∫ ξ : (ι → ℝ) × (κ → ℝ), ξ.1 i ^ 2 ∂𝒫 = ∫ x, x ^ 2 ∂μ := by
    rw [integral_fun_fst (fun x : ι → ℝ => x i ^ 2), probReal_univ, one_smul]
    exact integral_comp_eval (X := fun _ : ι => ℝ) (μ := fun _ => μ) (i := i)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
  refine ⟨(integrable_finsetSum _ fun i _ => h1 i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => h1 i]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (integral_nonneg fun x => sq_nonneg x) inv_mul_le_one

section Observations

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {h : Y → (κ → ℝ) × ℝ → ℝ}
  {m M : Y → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The overlap is measurable in the observations and the parameters of the model. -/
theorem measurable_uncurry_glmOverlapIntegrand [SigmaFinite μ]
    (hhm : Measurable (Function.uncurry h)) :
    Measurable fun z : Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) =>
      glmOverlapIntegrand μ (h z.1) z.2 := by
  have h1 : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) × ((ι → ℝ) × (κ → ℝ)) =>
      (r.1.1, glmStatistic r.2.1 r.2.2 r.1.2) := by
    simp only [glmStatistic_apply]
    fun_prop
  have h2 (i : ι) : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) ×
      ((ι → ℝ) × (κ → ℝ)) => r.2.1 i * h r.1.1 (glmStatistic r.2.1 r.2.2 r.1.2) :=
    (by fun_prop : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) ×
      ((ι → ℝ) × (κ → ℝ)) => r.2.1 i).mul (hhm.comp h1)
  simp only [glmOverlapIntegrand_def, glmPartition_def]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    ((h2 i).stronglyMeasurable.integral_prod_right'.measurable.pow_const 2).div
      (hhm.comp h1).stronglyMeasurable.integral_prod_right'.measurable).const_mul _

omit [MeasurableSpace Y] in
/-- The overlap is at most `B ^ 2 * M y` times an exponential of the side channel. -/
private theorem abs_glmOverlapIntegrand_le (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (y : Y)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    |glmOverlapIntegrand μ (h y) p| ≤ B ^ 2 * M y * exp (2 * glmSideBound B p) := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hM := nonneg_of_mem_Icc_mul_exp (hm y) (hh y)
  have h1 := glmOverlapIntegrand_mem_Icc hB (hhc y) (hm y).le hM (hh y) p
  have h2 := (glmPartition_mem_Icc hB (hhc y) (hm y).le hM (hh y) p).2
  rw [abs_of_nonneg h1.1, mul_assoc]
  refine h1.2.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.2 ?_) hM)) (sq_nonneg B))
  linarith [glmSideBound_nonneg hB0 p]

omit [SFinite ν] in
/-- The overlap is integrable over the observations and the Gaussian parameters. -/
theorem integrable_glmOverlapIntegrand (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (hi : Integrable M ν)
    (φ c d σ : ℝ) :
    Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmOverlapIntegrand μ (h z.1) (glmParam φ c d σ z.2)) (ν.prod γ[(κ × ι) ⊕ κ ⊕ ι]) :=
  integrable_comp_glmParam_prod (hB.exists.elim fun x hx => (abs_nonneg x).trans hx)
    (fun y => mul_nonneg (sq_nonneg B) (nonneg_of_mem_Icc_mul_exp (hm y) (hh y)))
    (hi.const_mul _) (measurable_uncurry_glmOverlapIntegrand hhm)
    (abs_glmOverlapIntegrand_le hB hhc hm hh) φ c d σ

/-- **The mean overlap is continuous** in the standard deviations `φ`, `c`, `d`, `σ`, which may
vanish. -/
theorem continuous_integral_integral_glmOverlapIntegrand (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (hi : Integrable M ν) :
    Continuous fun v : ℝ × ℝ × ℝ × ℝ => ∫ y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
      glmOverlapIntegrand μ (h y) (glmParam v.1 v.2.1 v.2.2.1 v.2.2.2 g)
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂ν := by
  have h0 := measurable_uncurry_glmOverlapIntegrand (κ := κ) (ι := ι) (μ := μ) hhm
  have h1 := abs_glmOverlapIntegrand_le (κ := κ) (ι := ι) hB hhc hm hh
  have h2 (y : Y) := continuous_glmOverlapIntegrand (κ := κ) (ι := ι) hB (hhc y) (hm y) (hh y)
  generalize glmOverlapIntegrand (κ := κ) (ι := ι) μ = G at h0 h1 h2 ⊢
  have h3 := continuous_integral_integral_glmParam (T := Unit) (b := M) (A := fun _ => B ^ 2)
    (G := fun y _ p => G (h y) p) (hB.exists.elim fun x hx => (abs_nonneg x).trans hx)
    continuous_const (fun _ => sq_nonneg B) (fun y => nonneg_of_mem_Icc_mul_exp (hm y) (hh y)) hi
    (fun _ => h0) (fun y => (h2 y).comp continuous_snd) fun y _ p => h1 y p
  exact h3.comp (.prodMk_right ())

omit [SFinite ν] in
/-- **The mean overlap increases with the information**: it is nondecreasing if a part of the hidden
noise becomes known, and if the side channel becomes stronger. -/
theorem integral_integral_glmOverlapIntegrand_mono (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (hi : Integrable M ν)
    (hs : ∀ y u, h y u = h y (u.1, 0) * exp u.2) {φ c d σ c' d' σ' : ℝ} (hc : c ^ 2 ≤ c' ^ 2)
    (hd : d ^ 2 ≤ d' ^ 2) (hσ : c ^ 2 + σ ^ 2 = c' ^ 2 + σ' ^ 2) :
    ∫ y, ∫ g, glmOverlapIntegrand μ (h y) (glmParam φ c d σ g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] ∂ν ≤
      ∫ y, ∫ g, glmOverlapIntegrand μ (h y) (glmParam φ c' d' σ' g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] ∂ν :=
  integral_mono (integrable_glmOverlapIntegrand hB hhm hhc hm hh hi ..).integral_prod_left
    (integrable_glmOverlapIntegrand hB hhm hhc hm hh hi ..).integral_prod_left fun y =>
      integral_glmOverlapIntegrand_mono hB (hhc y) (hm y) (hh y) (hs y) hc hd hσ

omit [MeasurableSpace Y] in
/-- Jensen's inequality for the overlap: the square of a posterior mean is at most the posterior
mean of the square. -/
private theorem glmOverlapIntegrand_le_integral (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (y : Y)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmOverlapIntegrand μ (h y) p ≤
      ∫ ξ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2) * h y (glmStatistic ξ.1 ξ.2 p) ∂𝒫 := by
  have hpos (u) : 0 < h y u := (mul_pos (hm y) (exp_pos _)).trans_le (hh y u).1
  have hZ := integrable_comp_glmStatistic (κ := κ) (ι := ι) hB (hhc y) (hm y).le
    (nonneg_of_mem_Icc_mul_exp (hm y) (hh y)) (hh y) p
  have hi (i : ι) : Integrable (fun ξ => ξ.1 i ^ 2 * h y (glmStatistic ξ.1 ξ.2 p)) 𝒫 :=
    hZ.bdd_mul (c := B ^ 2) (by fun_prop) ((ae_forall_abs_eval_fst_le hB).mono fun ξ h => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  have hq (i : ι) (ξ : (ι → ℝ) × (κ → ℝ)) :
      ‖ξ.1 i * h y (glmStatistic ξ.1 ξ.2 p)‖ ^ 2 / h y (glmStatistic ξ.1 ξ.2 p) =
        ξ.1 i ^ 2 * h y (glmStatistic ξ.1 ξ.2 p) := by
    rw [norm_eq_abs, sq_abs, mul_pow, div_eq_iff (hpos _).ne']
    ring
  have h1 (i : ι) := norm_sq_integral_div_integral_le (.of_forall fun ξ => hpos _) hZ
    (u := fun ξ : (ι → ℝ) × (κ → ℝ) => ξ.1 i * h y (glmStatistic ξ.1 ξ.2 p))
    ((by fun_prop : AEStronglyMeasurable (fun ξ : (ι → ℝ) × (κ → ℝ) => ξ.1 i) 𝒫).mul
      hZ.aestronglyMeasurable) (by simpa only [hq] using hi i)
  simp only [hq] at h1
  simp only [norm_eq_abs, sq_abs, ← glmPartition_def] at h1
  simp only [mul_assoc, Finset.sum_mul, integral_const_mul]
  rw [glmOverlapIntegrand_def, integral_finsetSum _ fun i _ => hi i]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) (by positivity)

/-- **The mean overlap is between zero and the second moment of the prior**, if the likelihood is a
probability density in the observations. -/
theorem integral_integral_glmOverlapIntegrand_mem_Icc (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2)) (hi : Integrable M ν)
    (h1 : ∀ u, ∫ y, h y u ∂ν = exp u.2) (φ c d σ : ℝ) :
    ∫ y, ∫ g, glmOverlapIntegrand μ (h y) (glmParam φ c d σ g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] ∂ν ∈
      Icc 0 (∫ x, x ^ 2 ∂μ) := by
  refine ⟨integral_nonneg fun y => integral_nonneg fun g => (glmOverlapIntegrand_mem_Icc hB (hhc y)
    (hm y).le (nonneg_of_mem_Icc_mul_exp (hm y) (hh y)) (hh y) _).1, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (ι → ℝ) × (κ → ℝ) → ℝ, ∀ ξ, F ξ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2 := ⟨_, fun _ => rfl⟩
  have hF0 (ξ) : 0 ≤ F ξ := by rw [hF]; positivity
  have hFi : Integrable F 𝒫 := by
    rw [funext hF]
    exact (integrable_and_integral_mean_sq_le hB).1
  have hFm : Measurable F := by
    rw [funext hF]
    fun_prop
  obtain ⟨h2, h3⟩ := integrable_and_integral_mul_exp_glmStatistic_snd hFi φ c d σ
  have hK : Integrable (fun q : Y × (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) =>
      F q.2.2 * h q.1 (glmStatistic q.2.2.1 q.2.2.2 (glmParam φ c d σ q.2.1)))
      (ν.prod (Measure.prod γ[(κ × ι) ⊕ κ ⊕ ι] 𝒫)) := by
    refine (hi.mul_prod h2).mono' ?_ (.of_forall fun q => ?_)
    · have h5 : Measurable fun q : Y × (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) =>
          (q.1, glmStatistic q.2.2.1 q.2.2.2 (glmParam φ c d σ q.2.1)) := by
        simp only [glmStatistic_apply, glmParam_def]
        fun_prop
      exact ((hFm.comp measurable_snd.snd).mul (hhm.comp h5)).aestronglyMeasurable
    · have h4 := hh q.1 (glmStatistic q.2.2.1 q.2.2.2 (glmParam φ c d σ q.2.1))
      rw [norm_mul, norm_of_nonneg (hF0 _),
        norm_of_nonneg ((mul_pos (hm _) (exp_pos _)).le.trans h4.1), mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4.2 (hF0 _)
  calc ∫ y, ∫ g, glmOverlapIntegrand μ (h y) (glmParam φ c d σ g) ∂γ[(κ × ι) ⊕ κ ⊕ ι] ∂ν
      ≤ ∫ y, ∫ q, F q.2 * h y (glmStatistic q.2.1 q.2.2 (glmParam φ c d σ q.1))
          ∂Measure.prod γ[(κ × ι) ⊕ κ ⊕ ι] 𝒫 ∂ν := by
        have hO := integrable_glmOverlapIntegrand (κ := κ) (ι := ι) hB hhm hhc hm hh hi φ c d σ
        refine integral_mono_ae hO.integral_prod_left hK.integral_prod_left ?_
        filter_upwards [hK.prod_right_ae, hO.prod_right_ae] with y h5 h6
        rw [integral_prod _ h5]
        refine integral_mono h6 h5.integral_prod_left fun g => ?_
        simpa only [hF] using glmOverlapIntegrand_le_integral hB hhc hm hh y (glmParam φ c d σ g)
    _ = ∫ ξ, F ξ ∂𝒫 := by
        rw [integral_integral_swap hK, ← h3]
        simp only [integral_const_mul, h1]
    _ ≤ ∫ x, x ^ 2 ∂μ := by
        simpa only [hF] using (integrable_and_integral_mean_sq_le hB).2

end Observations

end ProbabilityTheory
