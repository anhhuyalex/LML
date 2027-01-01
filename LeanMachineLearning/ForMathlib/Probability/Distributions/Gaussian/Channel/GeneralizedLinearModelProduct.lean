/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPath
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelObservations
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# The interpolating generalized linear model with independent observations

The observations `y k` are independent given their inputs, and each of them has the density
`f (y k) s` with respect to `ν` if the input is `s`. So the likelihood of all statistics is
`(∏ k, f (y k) (u k)) * exp u₀`, where `u₀` is the statistic of the side channel. This file shows
that a condition on the density `f` of one observation gives the hypotheses of the general theorem
on the derivative of the free entropy along the interpolation.

The condition is that `f y` lies between two constants `m y` and `M y`, that its first two
derivatives are at most `C y * f y`, and that `(1 + C y) ^ 2 * (M y * (1 + |log m y| + |log M y|))`
is integrable.

## Main declarations

* `ProbabilityTheory.glmProductLikelihood`: the likelihood of the statistics.
* `ProbabilityTheory.integrable_mul_log_glm_product`: the free entropy is an absolutely
  convergent integral.
* `ProbabilityTheory.hasDerivAt_integral_integral_mul_log_glm_product`: its derivative along the
  interpolation.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4 and Appendix A.5. There the density is smooth in the input because the observation
  contains Gaussian noise.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace ProbabilityTheory

variable {κ ι Y : Type*} [Fintype κ]

/-- The likelihood of the statistics `u` of an interpolating generalized linear model with the
independent observations `y k` of the density `f (y k)`. The second component of `u` is the
statistic of the side channel. -/
noncomputable def glmProductLikelihood (f : Y → ℝ → ℝ) (y : κ → Y) (u : (κ → ℝ) × ℝ) : ℝ :=
  (∏ k, f (y k) (u.1 k)) * exp u.2

theorem glmProductLikelihood_def (f : Y → ℝ → ℝ) (y : κ → Y) (u : (κ → ℝ) × ℝ) :
    glmProductLikelihood f y u = (∏ k, f (y k) (u.1 k)) * exp u.2 := rfl

/-- The likelihood is exponential in the statistic of the side channel. -/
theorem fderiv_glmProductLikelihood_side {f : Y → ℝ → ℝ} {y : κ → Y}
    (hf : ∀ k, Differentiable ℝ (f (y k))) (u : (κ → ℝ) × ℝ) :
    fderiv ℝ (glmProductLikelihood f y) u (0, 1) = glmProductLikelihood f y u := by
  have hd : DifferentiableAt ℝ (glmProductLikelihood f y) u := by
    simp only [funext (glmProductLikelihood_def f y)]
    fun_prop
  have h1 : HasDerivAt (fun s : ℝ => u + s • ((0 : κ → ℝ), (1 : ℝ))) (0, 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : κ → ℝ), (1 : ℝ))).const_add u
  have h2 := (show HasFDerivAt (glmProductLikelihood f y) _ (u + (0 : ℝ) • ((0 : κ → ℝ), (1 : ℝ)))
    by simpa using hd.hasFDerivAt).comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun s : ℝ => glmProductLikelihood f y (u + s • ((0 : κ → ℝ), (1 : ℝ))))
      (glmProductLikelihood f y u) 0 := by
    simpa [glmProductLikelihood_def] using
      (((hasDerivAt_id (0 : ℝ)).const_add u.2).exp).const_mul (∏ k, f (y k) (u.1 k))
  exact h2.unique h3

variable [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {C m M : Y → ℝ}

theorem measurable_glmProductLikelihood (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (glmProductLikelihood (κ := κ) f)) := by
  have h1 (k : κ) : Measurable fun r : (κ → Y) × ((κ → ℝ) × ℝ) => f (r.1 k) (r.2.1 k) := by
    have h2 : Measurable fun r : (κ → Y) × ((κ → ℝ) × ℝ) => (r.1 k, r.2.1 k) := by fun_prop
    exact hf.comp h2
  exact (Finset.measurable_prod _ fun k _ => h1 k).mul measurable_snd.snd.exp

/-- The density of the joint law of the interpolating model is measurable in the Gaussian
parameters, the hidden variables and the observations. -/
theorem measurable_glmProductLikelihood_glmStatistic [Fintype ι]
    (hf : Measurable (Function.uncurry f)) (φ c d σ : ℝ) :
    Measurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      glmProductLikelihood f z.2 (glmStatistic z.1.2.1 z.1.2.2 (glmParam φ c d σ z.1.1)) := by
  have h : Measurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      (z.2, glmStatistic z.1.2.1 z.1.2.2 (glmParam φ c d σ z.1.1)) := by
    simp only [glmStatistic_apply, glmParam_def]
    fun_prop
  exact (measurable_glmProductLikelihood hf).comp h

omit [MeasurableSpace Y] in
/-- The likelihood of all observations is between the products of the bounds. -/
theorem glmProductLikelihood_mem_Icc (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y))
    (y : κ → Y) (u : (κ → ℝ) × ℝ) : glmProductLikelihood f y u ∈
      Icc ((∏ k, m (y k)) * exp u.2) ((∏ k, M (y k)) * exp u.2) :=
  ⟨mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => (hm _).le) fun _ _ => (hf _ _).1)
      (exp_pos _).le,
    mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => (hm _).le.trans (hf _ _).1)
      fun _ _ => (hf _ _).2) (exp_pos _).le⟩

omit [MeasurableSpace Y] in
/-- The logarithms of products are at most products. -/
theorem prod_mul_one_add_abs_log_le (hm : ∀ y, 0 < m y) (hM : ∀ y, 0 < M y) (y : κ → Y) :
    (∏ k, M (y k)) * (1 + |log (∏ k, m (y k))| + |log (∏ k, M (y k))|) ≤
      ∏ k, M (y k) * (1 + |log (m (y k))| + |log (M (y k))|) := by
  rw [Finset.prod_mul_distrib, log_prod fun k _ => (hm (y k)).ne',
    log_prod fun k _ => (hM (y k)).ne']
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => (hM _).le)
  have h1 := add_le_add (Finset.abs_sum_le_sum_abs (fun k => log (m (y k))) Finset.univ)
    (Finset.abs_sum_le_sum_abs (fun k => log (M (y k))) Finset.univ)
  rw [← Finset.sum_add_distrib] at h1
  simp only [add_assoc]
  exact (add_le_add_right h1 1).trans (Finset.one_add_sum_le_prod _ _ fun k _ => by positivity)

omit [MeasurableSpace Y] in
/-- The condition on the channel for all observations follows from the one for one observation. -/
theorem glm_product_bound_le (hC : ∀ y, 0 ≤ C y) (hm : ∀ y, 0 < m y) (hM : ∀ y, 0 < M y)
    (y : κ → Y) :
    (1 + (5 * ∏ k, (1 + 4 * C (y k)) - 1) / 2) ^ 2 *
        ((∏ k, M (y k)) * (1 + |log (∏ k, m (y k))| + |log (∏ k, M (y k))|)) ≤
      25 * ∏ k, 16 * ((1 + C (y k)) ^ 2 * (M (y k) * (1 + |log (m (y k))| + |log (M (y k))|))) := by
  set P := ∏ k, (1 + 4 * C (y k)) with hP
  have hP1 : 1 ≤ P := Finset.one_le_prod₀ fun k _ => by linarith [hC (y k)]
  have h1 : (1 + (5 * P - 1) / 2) ^ 2 ≤ 25 * P ^ 2 := by nlinarith
  have h2 : P ^ 2 ≤ ∏ k, 16 * (1 + C (y k)) ^ 2 := by
    rw [hP, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun k _ => sq_nonneg _) fun k _ => ?_
    nlinarith [hC (y k)]
  calc _ ≤ 25 * (∏ k, 16 * (1 + C (y k)) ^ 2) *
        ∏ k, M (y k) * (1 + |log (m (y k))| + |log (M (y k))|) := by
        refine mul_le_mul (h1.trans (by linarith)) (prod_mul_one_add_abs_log_le hm hM y) ?_ ?_
        · exact mul_nonneg (Finset.prod_nonneg fun k _ => (hM _).le) (by positivity)
        · exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun k _ => by positivity)
    _ = _ := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        simp only [mul_assoc]

/-- **The integrability conditions on the channel.** If the function
`(1 + C) ^ 2 * M * (1 + |log m| + |log M|)` is integrable, then the smaller functions of the bounds
`C`, `m` and `M` that occur in the estimates are integrable, too. -/
theorem integrable_glm_bounds (hCm : Measurable C) (hMm : Measurable M) (hC : ∀ y, 0 ≤ C y)
    (hM : ∀ y, 0 ≤ M y)
    (hi : Integrable (fun y => (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|))) ν) :
    Integrable M ν ∧ Integrable (fun y => C y ^ 2 * M y) ν ∧
      Integrable (fun y => (1 + C y) ^ 2 * M y) ν ∧
      Integrable (fun y => M y * (1 + |log (m y)| + |log (M y)|)) ν := by
  have h1 (y : Y) : 1 ≤ (1 + C y) ^ 2 := one_le_pow₀ (by linarith [hC y])
  have hL (y : Y) : 0 ≤ M y * (1 + |log (m y)| + |log (M y)|) := mul_nonneg (hM y) (by positivity)
  have hJ : Integrable (fun y => (1 + C y) ^ 2 * M y) ν :=
    hi.mono' (((hCm.const_add 1).pow_const 2).mul hMm).aestronglyMeasurable (.of_forall fun y => by
      rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM y))]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hM y) ?_) (sq_nonneg _)
      linarith [abs_nonneg (log (m y)), abs_nonneg (log (M y))])
  refine ⟨hJ.mono' hMm.aestronglyMeasurable (.of_forall fun y => ?_),
    hJ.mono' ((hCm.pow_const 2).mul hMm).aestronglyMeasurable (.of_forall fun y => ?_), hJ,
    hi.mono' ?_ (.of_forall fun y => ?_)⟩
  · rw [norm_of_nonneg (hM y)]
    exact le_mul_of_one_le_left (hM y) (h1 y)
  · rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM y))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hC y) (by linarith) 2) (hM y)
  · refine ((((hCm.const_add 1).pow_const 2).inv.aestronglyMeasurable (μ := ν)).mul hi.1).congr
      (.of_forall fun y => ?_)
    exact inv_mul_cancel_left₀ (zero_lt_one.trans_le (h1 y)).ne' _
  · rw [norm_of_nonneg (hL y)]
    exact le_mul_of_one_le_left (hL y) (h1 y)

variable [SigmaFinite ν] [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

/-- **The free entropy of the interpolating model is an absolutely convergent integral over the
observations and the Gaussian variables**, if the density `f y` of one observation is continuous and
between `m y` and `M y`, and `M y * (1 + |log (m y)| + |log (M y)|)` is integrable. -/
theorem integrable_mul_log_glm_product (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (hfc : ∀ y, Continuous (f y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y))
    (hi : Integrable (fun y => M y * (1 + |log (m y)| + |log (M y)|)) ν) (φ c d σ : ℝ) :
    Integrable (fun z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmPartition μ (glmProductLikelihood f z.1) (glmParam φ c d σ z.2) *
        log (glmPartition μ (glmProductLikelihood f z.1) (glmParam φ c d σ z.2)))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have hM (y : Y) : 0 < M y := (hm y).trans_le ((hf y 0).1.trans (hf y 0).2)
  refine integrable_mul_log_glm hB (measurable_glmProductLikelihood hfm) (fun y => ?_)
    (fun y => Finset.prod_pos fun k _ => hm (y k)) (glmProductLikelihood_mem_Icc hm hf)
    (prod_mul_one_add_abs_log_le hm hM) (.fintype_prod fun _ => hi) φ c d σ
  simp only [funext (glmProductLikelihood_def f y)]
  have h1 (k : κ) := hfc (y k)
  fun_prop

variable {φ φ' c c' d d' σ σ' : ℝ → ℝ} {t : ℝ}

/-- **The derivative of the free entropy along the interpolation for independent observations.** The
density `f y` of one observation is between `m y` and `M y`, its first two derivatives are at most
`C y * f y`, and one function of these constants is integrable (`hi`). The law `μ` of the
coordinates of the signal is bounded. The standard deviations `φ`, `c`, `d` and `σ` are continuously
differentiable near `t`. -/
theorem hasDerivAt_integral_integral_mul_log_glm_product [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (H : ∀ y, HasLogBoundedDerivs (f y) (C y))
    (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y))
    (hi : Integrable (fun y => (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|))) ν)
    (hφ : ∀ᶠ s in 𝓝 t, HasDerivAt φ (φ' s) s) (hφ' : ∀ᶠ s in 𝓝 t, ContinuousAt φ' s)
    (hc : ∀ᶠ s in 𝓝 t, HasDerivAt c (c' s) s) (hc' : ∀ᶠ s in 𝓝 t, ContinuousAt c' s)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt d (d' s) s) (hd' : ∀ᶠ s in 𝓝 t, ContinuousAt d' s)
    (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s) (hσ' : ∀ᶠ s in 𝓝 t, ContinuousAt σ' s) :
    HasDerivAt (fun s => ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
        glmPartition μ (glmProductLikelihood f y) (glmParam (φ s) (c s) (d s) (σ s) g) *
          log (glmPartition μ (glmProductLikelihood f y) (glmParam (φ s) (c s) (d s) (σ s) g))
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν)
      (∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ, glmEntropyDeriv μ (glmProductLikelihood f y)
        (φ' t * φ t) (c' t * c t) (d' t * d t) (σ' t * σ t) (glmParam (φ t) (c t) (d t) (σ t) g)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν) t := by
  have hM (y : Y) : 0 < M y := (hm y).trans_le ((hf y 0).1.trans (hf y 0).2)
  exact hasDerivAt_integral_integral_mul_log_glm hB (measurable_glmProductLikelihood hfm)
    (fun y => hasLogBoundedDerivs_prod_mul_exp fun k => H (y k))
    (fun y => fderiv_glmProductLikelihood_side fun k => (H (y k)).differentiable)
    (fun y => Finset.prod_pos fun k _ => hm (y k)) (glmProductLikelihood_mem_Icc hm hf)
    (glm_product_bound_le (fun y => (H y).nonneg) hm hM)
    ((Integrable.fintype_prod fun _ => hi.const_mul 16).const_mul 25)
    hφ hφ' hc hc' hd hd' hσ hσ'

end ProbabilityTheory
