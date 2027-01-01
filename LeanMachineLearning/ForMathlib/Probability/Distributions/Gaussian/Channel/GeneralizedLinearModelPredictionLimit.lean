/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelSignObservation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianCovarianceMap
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DisjointUnion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannelMixture
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignOutputChannel
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# A lower bound for the optimal prediction in a generalized linear model

A new observation of a generalized linear model has the input `s = φ · x / √n` with a new row `φ`
of the design. This file shows that the mean square of the optimal prediction of `k s` is, in the
limit, at least the value for a Gaussian input of which a part of the variance `q` is known, where
`q` is the optimal overlap of the replica-symmetric formula. Here `k s = ∫ h y f y s dν(y)` is the
mean of a bounded function `h` of the observation.

A small fraction `ε` of the observations is replaced by weak random signs with the bias `δ h`, or by
fair signs. The free entropies of both models converge to replica-symmetric formulas. Their
difference is bounded below by the optimal overlap for the model with fair signs, and above by the
mean square of the prediction. Then `δ` and `ε` tend to zero.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.mul_outputFreeEntropy_le_glmSideRSFreeEntropy_sub`: the
  difference of two formulas for channels that agree with a given probability.
* `ProbabilityTheory.IsRegularOutputChannel.eventually_lt_glmPredictionSecondMoment`: the lower
  bound.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 5.1. The source adds a small number of test observations and computes the optimal
  generalization error with a second interpolation. No source found for the proof here.
-/

public section

open Filter MeasureTheory Real Set TauCeti
open scoped Topology

namespace ProbabilityTheory.IsRegularOutputChannel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}
  {C m M : Y → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

/-- **The difference of two formulas for channels that agree with probability `a`.** With
probability `b = 1 - a` the observation is made with the channel `g` in the first model, and with a
channel `g'` without information in the second model. The difference of the formulas is at least
`α b` times the free entropy of `g` at an optimal overlap `q` of the channel `f` with `α a`
observations per coordinate. -/
theorem mul_outputFreeEntropy_le_glmSideRSFreeEntropy_sub {Y' : Type*} [MeasurableSpace Y']
    {ν' : Measure Y'} [SigmaFinite ν'] {g g' : Y' → ℝ → ℝ} {C₁ m₁ M₁ C₂ m₂ M₂ : Y' → ℝ}
    {a b γ q : ℝ}
    (hf : IsRegularOutputChannel ν f C m M) (hg : IsRegularOutputChannel ν' g C₁ m₁ M₁)
    (hg' : IsRegularOutputChannel ν' g' C₂ m₂ M₂) (h2 : Integrable (fun x => x ^ 2) μ)
    (hg0 : ∀ p ∈ Icc 0 (∫ x, x ^ 2 ∂μ), outputFreeEntropy ν' g' (∫ x, x ^ 2 ∂μ) p ≤ 0)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hq : IsOptimalGLMOverlap μ ν f (α * a) γ q) :
    α * b * outputFreeEntropy ν' g (∫ x, x ^ 2 ∂μ) q ≤
      glmSideRSFreeEntropy μ (ν.map Sum.inl + ν'.map Sum.inr)
          (Sum.elim (fun y s => a * f y s) fun y s => b * g y s) α γ -
        glmSideRSFreeEntropy μ (ν.map Sum.inl + ν'.map Sum.inr)
          (Sum.elim (fun y s => a * f y s) fun y s => b * g' y s) α γ := by
  have := sigmaFinite_map_inl_add_map_inr (μ := ν) (ν := ν')
  have hF := hf.sumElim hg ha hb hab
  have hF' := hf.sumElim hg' ha hb hab
  have hqm := hq.mem_Icc h2 hγ
  obtain ⟨r, hr, rfl, h⟩ := hq
  obtain ⟨p, hp⟩ := hF'.exists_isOptimalGLMOverlap h2 hα hγ
  have hpm := hp.mem_Icc h2 hγ
  obtain ⟨t, ht, rfl, h'⟩ := hp
  have h1 := hF.add_sub_le_glmSideRSFreeEntropy h2 hα hγ hr
  have h3 := hf.add_sub_le_glmSideRSFreeEntropy h2 (mul_nonneg hα ha.le) hγ ht
  rw [hf.outputFreeEntropy_sumElim hg ha hb hqm] at h1
  rw [hf.outputFreeEntropy_sumElim hg' ha hb hpm] at h'
  have h4 := mul_le_mul_of_nonneg_left (hg0 _ hpm) (mul_nonneg hα hb.le)
  rw [h']
  linarith

variable {h : Y → ℝ} {δ ε : ℝ}

omit [SigmaFinite ν] in
/-- The density of an observation that is replaced by a weak sign with probability `ε`. -/
private theorem partialGarblingDensity_sign_eq (hf : IsRegularOutputChannel ν f C m M)
    (hh : Measurable h) (hh1 : ∀ y, |h y| ≤ 1) (δ : ℝ) :
    (fun z s => partialGarblingDensity ν ε (fun (u : ℤˣ) y => 1 + δ * ((u : ℤ) : ℝ) * h y)
      (fun y => f y s) z) = Sum.elim (fun y s => (1 - ε) * f y s)
        fun (u : ℤˣ) s => ε * (1 + δ * ((u : ℤ) : ℝ) * ∫ y, h y * f y s ∂ν) := by
  ext (y | u) s
  · rw [partialGarblingDensity_def]
    rfl
  · rw [partialGarblingDensity_def]
    exact congrArg (ε * ·) (hf.integral_one_add_mul_density hh hh1 _ s)

/-- The lower bound for a fixed probability `ε` of a sign and a fixed bias `δ`. -/
private theorem eventually_lt_glmPredictionSecondMoment_of_add_lt {T : Type*} {l : Filter T}
    {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {B : ℝ}
    (hf : IsRegularOutputChannel ν f C m M) (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hh : Measurable h)
    (hh1 : ∀ y, |h y| ≤ 1) (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) (hε : ε ∈ Ioo 0 1) (hδ0 : 0 < δ)
    (hδ : |δ| ≤ 1 / 2) {q b : ℝ} (hq : IsOptimalGLMOverlap μ ν f (α * (1 - ε)) 0 q)
    (hb : b + 12 * δ ^ 2 < splitIntegral (fun t => t ^ 2) (fun s => ∫ y, h y * f y s ∂ν)
      (gaussianReal 0 q.toNNReal) (gaussianReal 0 (∫ x, x ^ 2 ∂μ - q).toNNReal)) :
    ∀ᶠ i in l, b < glmPredictionSecondMoment (κ i) (ι i) μ ν f fun s => ∫ y, h y * f y s ∂ν := by
  have := sigmaFinite_map_inl_add_map_inr (μ := ν) (ν := uniformOn (univ : Set ℤˣ))
  have h2 : Integrable (fun x => x ^ 2) μ := integrable_pow_of_ae_abs_le hB 2
  have hkm := hf.measurable_integral_mul_density hh
  have hk1 := hf.abs_integral_mul_density_le hh1
  have hg (d : ℝ) (hd : |d| < 1) := hf.sign hh hh1 hd
  have h0 : |(0 : ℝ)| < 1 := by simp
  have hδ1 : |δ| < 1 := hδ.trans_lt (by norm_num)
  have hgap := hf.mul_outputFreeEntropy_le_glmSideRSFreeEntropy_sub (hg δ hδ1) (hg 0 h0) h2
    (fun p _ => by simpa using (abs_le.1 (abs_outputFreeEntropy_sign_sub_le (δ := 0) hkm hk1
      (by simp) (∫ x, x ^ 2 ∂μ) p)).2) (sub_pos.2 hε.2) hε.1 (by ring) hα.le le_rfl hq
  have hΨ := (abs_le.1 (abs_outputFreeEntropy_sign_sub_le hkm hk1 hδ (∫ x, x ^ 2 ∂μ) q)).1
  have hinv : Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹) l (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hcard).inv_tendsto_atTop
  have hlim' : Tendsto (fun i => ((Fintype.card (κ i) : ℝ) + 1) / Fintype.card (ι i)) l (𝓝 α) := by
    simpa only [add_div, one_div, add_zero] using hlim.add hinv
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun d => glmRSFreeEntropy μ
      (ν.map Sum.inl + (uniformOn (univ : Set ℤˣ)).map Sum.inr)
      (Sum.elim (fun y s => (1 - ε) * f y s)
        fun (u : ℤˣ) s => ε * (1 + d * ((u : ℤ) : ℝ) * ∫ y, h y * f y s ∂ν)) α := ⟨_, rfl⟩
  have hF (d : ℝ) (hd : |d| < 1) : Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (Option (κ i)) (ι i) μ
        (ν.map Sum.inl + (uniformOn (univ : Set ℤˣ)).map Sum.inr) (fun z s => partialGarblingDensity
          ν ε (fun (u : ℤˣ) y => 1 + d * ((u : ℤ) : ℝ) * h y) (fun y => f y s) z)) l (𝓝 (R d)) := by
    rw [hR, hf.partialGarblingDensity_sign_eq hh hh1 d]
    exact (hf.sumElim (hg d hd) (sub_pos.2 hε.2) hε.1 (by ring)).tendsto_glmFreeEntropy hB
      (by simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one] using hlim') hcard
  have hc : α * (ε * (δ ^ 2 / 2 * b + 3 * δ ^ 4)) < R δ - R 0 := by
    simp only [glmSideRSFreeEntropy_zero] at hgap
    rw [hR]
    refine lt_of_lt_of_le ?_ hgap
    rw [mul_assoc]
    refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ hε.1) hα
    linarith [mul_lt_mul_of_pos_left hb (by positivity : 0 < δ ^ 2 / 2)]
  filter_upwards [(hlim'.mul_const (ε * (δ ^ 2 / 2 * b + 3 * δ ^ 4))).eventually_lt
    ((hF δ hδ1).sub (hF 0 h0)) hc] with i hi
  have hn : (0 : ℝ) < Fintype.card (ι i) := by exact_mod_cast Fintype.card_pos
  have hfin := hf.glmFreeEntropy_sign_sub_le (κ := κ i) (ι := ι i) μ hh hh1 hδ hε
  simp only [zero_mul, add_zero] at hi
  rw [← mul_sub, div_eq_inv_mul, mul_assoc] at hi
  have h3 := (lt_of_mul_lt_mul_left hi (inv_nonneg.2 hn.le)).trans_le hfin
  rw [mul_left_comm] at h3
  have h4 := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h3 hε.1.le) (by positivity)
  exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_right h4) (by positivity)

omit [SigmaFinite ν] in
/-- The mean output of a regular channel is a continuous function of the input. -/
theorem continuous_integral_mul_density [SFinite ν] (hf : IsRegularOutputChannel ν f C m M)
    (hh : Measurable h) (hh1 : ∀ y, |h y| ≤ 1) : Continuous fun s => ∫ y, h y * f y s ∂ν := by
  have hc := ((hf.sign hh hh1 (δ := 1 / 2) (by norm_num [abs_of_pos])).hasLogBoundedDerivs
    1).contDiff.continuous
  convert (hc.sub (continuous_const (y := 1))).const_mul 2 using 2 with s
  simp

/-- The mean of the square of `E[k (V + W) | V]` for two Gaussian variables `V` and `W` with the
variances `q` and `c - q`, as a covariance. -/
private theorem splitIntegral_sq_eq_gaussianCovMap {k : ℝ → ℝ} (hk : Measurable k) {c q : ℝ}
    (hq : q ∈ Icc 0 c) : splitIntegral (fun t => t ^ 2) k (gaussianReal 0 q.toNNReal)
      (gaussianReal 0 (c - q).toNNReal) = gaussianCovMap k c q := by
  have h := splitIntegral_gaussianReal_sq (J := fun t => t ^ 2) (by fun_prop) hk √q √(c - q)
  rwa [sq_sqrt hq.1, sq_sqrt (sub_nonneg.2 hq.2)] at h

/-- **A lower bound for the optimal prediction.** Let the output channel be regular and the prior
bounded, let the number of coordinates of the signal tend to infinity and the number of observations
per coordinate to `α > 0`. Let `q` be the only optimal overlap of the replica-symmetric formula, and
let `k s` be the mean of a function `h` with values in `[-1, 1]` of an observation with the input
`s`. Then the mean square of the optimal prediction of `k s` for a new observation is eventually
larger than every number below `E[E[k (√q z + √(ρ - q) w) | z] ^ 2]`, where `z` and `w` are
independent standard Gaussian variables and `ρ` is the second moment of the prior. -/
theorem eventually_lt_glmPredictionSecondMoment {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {B : ℝ}
    (hf : IsRegularOutputChannel ν f C m M) (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hh : Measurable h)
    (hh1 : ∀ y, |h y| ≤ 1) (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q b : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q)
    (hb : b < gaussianCovMap (fun s => ∫ y, h y * f y s ∂ν) (∫ x, x ^ 2 ∂μ) q) :
    ∀ᶠ i in l, b < glmPredictionSecondMoment (κ i) (ι i) μ ν f fun s => ∫ y, h y * f y s ∂ν := by
  have h2 : Integrable (fun x => x ^ 2) μ := integrable_pow_of_ae_abs_le hB 2
  obtain ⟨Q, hQ, hQt⟩ := hf.exists_isOptimalGLMOverlap_tendsto h2 hα.le le_rfl hq
  have hpos {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : 0 ≤ α * (1 - ε) :=
    mul_nonneg hα.le (sub_nonneg.2 hε.2.le)
  have h01 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ht : Tendsto (fun ε : ℝ => (α * (1 - ε), (0 : ℝ))) (𝓝[>] 0) (𝓝[Ici 0 ×ˢ Ici 0] (α, 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h01.mono fun ε hε => ⟨hpos hε, mem_Ici.2 le_rfl⟩⟩
    have hc : Continuous fun ε : ℝ => (α * (1 - ε), (0 : ℝ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hM := (((continuous_gaussianCovMap (hf.continuous_integral_mul_density hh hh1)
    (hf.abs_integral_mul_density_le hh1) (∫ x, x ^ 2 ∂μ)).tendsto q).comp (hQt.comp ht))
  obtain ⟨ε, hε, hbε⟩ := (h01.and (hM.eventually_const_lt hb)).exists
  have hopt := hQ _ 0 (hpos hε) le_rfl
  simp only [Function.comp_apply] at hbε
  rw [← splitIntegral_sq_eq_gaussianCovMap (hf.measurable_integral_mul_density hh)
    (hopt.mem_Icc h2 le_rfl)] at hbε
  -- a small bias of the signs
  have hδ {A : ℝ} (hA : b < A) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ |δ| ≤ 1 / 2 ∧ b + 12 * δ ^ 2 < A := by
    have h1 : Tendsto (fun δ : ℝ => b + 12 * δ ^ 2) (𝓝[>] 0) (𝓝 b) := by
      have hc : Continuous fun δ : ℝ => b + 12 * δ ^ 2 := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), h1.eventually_lt_const hA]
      with δ h3 h4
    exact ⟨h3.1, (abs_of_pos h3.1).trans_le h3.2, h4⟩
  obtain ⟨δ, hδ0, hδ1, hbδ⟩ := (hδ hbε).exists
  exact hf.eventually_lt_glmPredictionSecondMoment_of_add_lt hB hh hh1 hα hlim hcard hε hδ0 hδ1 hopt
    hbδ

end ProbabilityTheory.IsRegularOutputChannel
