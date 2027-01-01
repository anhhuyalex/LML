/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound

/-!
# The derivative of the free entropy of an interpolating generalized linear model

The observations of a generalized linear model have a density `h y` with respect to a measure `ν`,
and the mean of `Z log Z` over the reference measure is the mean of `log Z` over the model. This
file integrates the derivative along the interpolation over the observations `y`. The only
hypothesis on the channel is that one function of `y`, made of the constants of `h y`, is
integrable.

## Main results

* `ProbabilityTheory.integrable_mul_log_glm`: the free entropy is an absolutely convergent integral
  over the observations and the Gaussian variables.
* `ProbabilityTheory.hasDerivAt_integral_integral_mul_log_glm`: its derivative along the
  interpolation.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4 and Appendix A.5.
-/

public section

open MeasureTheory Real Set Filter Topology

namespace ProbabilityTheory

variable {κ ι Y : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Y] {ν : Measure Y}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ} {C m M : Y → ℝ} {h : Y → (κ → ℝ) × ℝ → ℝ}

/-- The exponential of the bound of the side channel has an integrable majorant, which is the same
for all strengths of the side channel up to `D ^ 2`. -/
theorem exists_integrable_exp_glmSideBound_le (hB : 0 ≤ B) (D : ℝ) :
    ∃ E : ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ, Integrable E (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∀ g (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)), |p.1.2| ≤ D ^ 2 →
        (∀ i, |p.2 (.inr (.inr i))| ≤ D * |g (.inr (.inr i))|) →
          exp (2 * glmSideBound B p) ≤ E g := by
  refine ⟨fun g => exp (D ^ 2 * (Fintype.card ι * B ^ 2)) *
    exp (∑ j, Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 2 * (B * D)) j * |g j|),
    (integrable_exp_sum_mul_abs_pi_stdGaussian _).const_mul _, fun g p h1 h2 => ?_⟩
  beta_reduce
  rw [← exp_add, exp_le_exp, glmSideBound_def]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
    zero_add, ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i) hB
  rw [← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Fintype.card ι * B ^ 2)
  linarith

/-- The partition function is measurable in the observations and the parameters of the model. -/
theorem measurable_uncurry_glmPartition (hhm : Measurable (Function.uncurry h)) :
    Measurable fun z : Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) => glmPartition μ (h z.1) z.2 := by
  have h1 : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) × ((ι → ℝ) × (κ → ℝ)) =>
      (r.1.1, glmStatistic r.2.1 r.2.2 r.1.2) := by
    simp only [glmStatistic_apply]
    fun_prop
  exact (hhm.comp h1).stronglyMeasurable.integral_prod_right'.measurable

/-- The mean of `Z log Z` over the Gaussian variables is a measurable function of the
observations. -/
private theorem aestronglyMeasurable_integral_mul_log_glm (hhm : Measurable (Function.uncurry h))
    {q : ((κ × ι) ⊕ κ ⊕ ι → ℝ) → (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)} (hq : Measurable q) :
    AEStronglyMeasurable (fun y => ∫ g, glmPartition μ (h y) (q g) *
      log (glmPartition μ (h y) (q g)) ∂Measure.pi fun _ => gaussianReal 0 1) ν := by
  have h3 : Measurable fun r : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) => glmPartition μ (h r.1) (q r.2) :=
    (measurable_uncurry_glmPartition hhm).comp (measurable_fst.prodMk (hq.comp measurable_snd))
  exact (h3.mul h3.log).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

omit [Fintype κ] [Fintype ι] in
/-- The parameters of the side channel are bounded by its strength and its Gaussian variables. -/
theorem abs_glmParam_side_le {d D : ℝ} (hd : |d| ≤ D) (φ c σ : ℝ)
    (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) : |(glmParam φ c d σ g).1.2| ≤ D ^ 2 ∧
      ∀ i, |(glmParam φ c d σ g).2 (.inr (.inr i))| ≤ D * |g (.inr (.inr i))| := by
  simp only [glmParam_def, Sum.elim_inr, abs_mul, abs_pow]
  exact ⟨pow_le_pow_left₀ (abs_nonneg _) hd 2, fun i =>
    mul_le_mul_of_nonneg_right hd (abs_nonneg _)⟩

omit [Fintype κ] [Fintype ι] in
private theorem measurable_glmParam (φ c d σ : ℝ) :
    Measurable (glmParam (κ := κ) (ι := ι) φ c d σ) := by
  simp only [funext fun g => glmParam_def (κ := κ) (ι := ι) φ c d σ g]
  fun_prop

omit [Fintype κ] in
/-- The upper constant in the bounds of a likelihood is nonnegative. -/
theorem nonneg_of_mem_Icc_mul_exp {f : (κ → ℝ) × ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hf : ∀ u, f u ∈ Icc (m * exp u.2) (M * exp u.2)) : 0 ≤ M :=
  nonneg_of_mul_nonneg_left ((mul_nonneg hm.le (exp_pos _).le).trans
    ((hf 0).1.trans (hf 0).2)) (exp_pos _)

/-- A measurable function of the observation and the parameters of the model which is at most an
integrable function of the observation times the exponential of twice the bound of the side channel
is integrable over the observations and the Gaussian parameters. -/
theorem integrable_comp_glmParam_prod (hB : 0 ≤ B)
    {G : Y → (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ} {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y)
    (hi : Integrable b ν) (hm : Measurable (Function.uncurry G))
    (hG : ∀ y p, |G y p| ≤ b y * exp (2 * glmSideBound B p)) (φ c d σ : ℝ) :
    Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) => G z.1 (glmParam φ c d σ z.2))
      (ν.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  obtain ⟨E, hE, hle⟩ := exists_integrable_exp_glmSideBound_le (κ := κ) (ι := ι) hB |d|
  refine (hi.mul_prod hE).mono' (hm.comp (measurable_fst.prodMk
    ((measurable_glmParam φ c d σ).comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun z => (hG _ _).trans (mul_le_mul_of_nonneg_left ?_ (hb0 _)))
  have h := abs_glmParam_side_le (le_refl |d|) φ c σ z.2
  exact hle z.2 _ h.1 h.2

/-- **The free entropy is an absolutely convergent integral over the observations and the Gaussian
variables.** The likelihoods `h y` are bounded by `hh`. The hypothesis on the channel is that a
function of the bounds has an integrable majorant `b`. -/
theorem integrable_mul_log_glm (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2))
    {b : Y → ℝ} (hb : ∀ y, M y * (1 + |log (m y)| + |log (M y)|) ≤ b y) (hi : Integrable b ν)
    (φ c d σ : ℝ) :
    Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmPartition μ (h z.1) (glmParam φ c d σ z.2) *
        log (glmPartition μ (h z.1) (glmParam φ c d σ z.2)))
      (ν.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hM (y : Y) : 0 ≤ M y := nonneg_of_mem_Icc_mul_exp (hm y) (hh y)
  have hZ := measurable_uncurry_glmPartition (κ := κ) (ι := ι) (μ := μ) hhm
  refine integrable_comp_glmParam_prod (b := fun y => 2 * b y)
    (G := fun y p => glmPartition μ (h y) p * log (glmPartition μ (h y) p)) hB0
    (fun y => mul_nonneg zero_le_two ((mul_nonneg (hM y) (by positivity)).trans (hb y)))
    (hi.const_mul 2) (hZ.mul hZ.log) (fun y p => ?_) φ c d σ
  have h1 := glmPartition_mem_Icc hB (hhc y) (hm y).le (hM y) (hh y) p
  have hz0 := (mul_pos (hm y) (exp_pos _)).trans_le h1.1
  rw [abs_mul, abs_of_pos hz0]
  exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_two) hz0.le).trans
    (mul_two_add_abs_log_le (hm y) (glmSideBound_nonneg hB0 _) h1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y) zero_le_two) (exp_pos _).le)

variable {φ φ' c c' d d' σ σ' : ℝ → ℝ} {t : ℝ}

/-- **The derivative of the free entropy along the interpolation.** The observations have the
density `h y` with respect to `ν`, and `h y` is exponential in the statistic of the side channel
(`hexp`). The constants `C y`, `m y` and `M y` bound the derivatives and the values of `h y`, and
one function of them has an integrable majorant `b`. The law `μ` of the coordinates of the signal is
bounded. The standard deviations `φ`, `c`, `d` and `σ` are continuously differentiable near `t`. -/
theorem hasDerivAt_integral_integral_mul_log_glm [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (H : ∀ y, HasLogBoundedDerivs (h y) (C y))
    (hexp : ∀ y u, fderiv ℝ (h y) u (0, 1) = h y u) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2))
    {b : Y → ℝ} (hb : ∀ y, (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|)) ≤ b y)
    (hi : Integrable b ν)
    (hφ : ∀ᶠ s in 𝓝 t, HasDerivAt φ (φ' s) s) (hφ' : ∀ᶠ s in 𝓝 t, ContinuousAt φ' s)
    (hc : ∀ᶠ s in 𝓝 t, HasDerivAt c (c' s) s) (hc' : ∀ᶠ s in 𝓝 t, ContinuousAt c' s)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt d (d' s) s) (hd' : ∀ᶠ s in 𝓝 t, ContinuousAt d' s)
    (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s) (hσ' : ∀ᶠ s in 𝓝 t, ContinuousAt σ' s) :
    HasDerivAt (fun s => ∫ y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
        glmPartition μ (h y) (glmParam (φ s) (c s) (d s) (σ s) g) *
          log (glmPartition μ (h y) (glmParam (φ s) (c s) (d s) (σ s) g))
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂ν)
      (∫ y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ, glmEntropyDeriv μ (h y) (φ' t * φ t) (c' t * c t)
        (d' t * d t) (σ' t * σ t) (glmParam (φ t) (c t) (d t) (σ t) g)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂ν) t := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  set A : ℝ → ℝ := fun s => 2 * (Fintype.card κ * (|φ' s * φ s| * (Fintype.card ι * B ^ 2) +
    |c' s * c s| + |σ' s * σ s|) + |d' s * d s| * (Fintype.card ι * B ^ 2)) with hA
  have cd := hd.self_of_nhds.continuousAt
  have hAc : ContinuousAt A t := by
    have h1 := hφ'.self_of_nhds.mul hφ.self_of_nhds.continuousAt
    have h2 := hc'.self_of_nhds.mul hc.self_of_nhds.continuousAt
    have h3 := hd'.self_of_nhds.mul cd
    have h4 := hσ'.self_of_nhds.mul hσ.self_of_nhds.continuousAt
    exact continuousAt_const.mul ((continuousAt_const.mul
      (((h1.abs.mul continuousAt_const).add h2.abs).add h4.abs)).add
        (h3.abs.mul continuousAt_const))
  obtain ⟨E, hE, hle⟩ := exists_integrable_exp_glmSideBound_le (κ := κ) (ι := ι) hB0 (|d t| + 1)
  have hev : ∀ᶠ s in 𝓝 t, A s ≤ A t + 1 ∧ |d s| ≤ |d t| + 1 :=
    (hAc.eventually_le_const (lt_add_one _)).and (cd.abs.eventually_le_const (lt_add_one _))
  have hK (y : Y) : 0 ≤ M y * (1 + |log (m y)| + |log (M y)|) :=
    mul_nonneg (nonneg_of_mem_Icc_mul_exp (hm y) (hh y)) (by positivity)
  refine hasDerivAt_integral_of_dominated_loc_of_hasDerivAt
    (F' := fun s y => ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ, glmEntropyDeriv μ (h y) (φ' s * φ s)
      (c' s * c s) (d' s * d s) (σ' s * σ s) (glmParam (φ s) (c s) (d s) (σ s) g)
        ∂Measure.pi fun _ => gaussianReal 0 1)
    (bound := fun y => (A t + 1) * (∫ g, E g ∂Measure.pi fun _ => gaussianReal 0 1) * b y)
    (hev.and (hφ.eventually_nhds.and (hφ'.and (hc.eventually_nhds.and (hc'.and
      (hd.eventually_nhds.and (hd'.and (hσ.eventually_nhds.and hσ'))))))))
    (.of_forall fun s =>
      aestronglyMeasurable_integral_mul_log_glm hhm (measurable_glmParam _ _ _ _))
    (integrable_mul_log_glm hB hhm (fun y => (H y).contDiff.continuous) hm hh
      (fun y => (le_mul_of_one_le_left (hK y)
        (one_le_pow₀ (le_add_of_nonneg_right (H y).nonneg))).trans (hb y)) hi _ _ _
          _).integral_prod_left
    (.of_forall fun y s hs => ?_) (hi.const_mul _) (.of_forall fun y s hs => ?_)
  · refine (norm_integral_le_of_norm_le (hE.const_mul ((A t + 1) * b y))
      (.of_forall fun g => ?_)).trans_eq (by rw [integral_const_mul]; ring)
    have h3 := abs_glmParam_side_le hs.1.2 (φ s) (c s) (σ s) g
    refine (abs_glmEntropyDeriv_le hB (H y) (hm y) (hh y) _ _ _ _ _).trans ?_
    have hA0 : 0 ≤ A s := by positivity
    have hK' := mul_nonneg (sq_nonneg (1 + C y)) (hK y)
    exact mul_le_mul (mul_le_mul hs.1.1 (hb y) hK' (hA0.trans hs.1.1)) (hle g _ h3.1 h3.2)
      (exp_pos _).le (mul_nonneg (hA0.trans hs.1.1) (hK'.trans (hb y)))
  · obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    exact hasDerivAt_integral_mul_log_glm hB (H y) (hexp y) h1 h2 h3 h4 h5 h6 h7 h8

end ProbabilityTheory
