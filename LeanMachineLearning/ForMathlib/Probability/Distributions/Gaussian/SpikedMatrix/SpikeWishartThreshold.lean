/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.LinearEstimatorBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikePhaseTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartSecondMoment
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The information-theoretic threshold of the spiked Wishart model

Let `Y = √(lam / n) u v^T + Z` be the observation of the spiked Wishart model, with `m / n → α > 0`.
Without the observation, the best estimator of `u v^T` is the constant `E u · E v`. This file
defines the critical signal-to-noise ratio, above which the observation gives a better estimator in
the limit of large matrices.

The optimal overlaps `(q₁, q₂)` of the replica-symmetric formula satisfy `q₁ ≥ (E u)²` and
`q₂ ≥ (E v)²`, and their product is nondecreasing in `lam`. Below the threshold both are equalities.
So the optimal overlaps are unique there, and the limit of the error needs no exceptional values of
`lam`.

## Main results

* `ProbabilityTheory.spikeWishartThreshold`: the threshold.
* `ProbabilityTheory.IsOptimalSpikeWishartOverlap.mul_le_mul_of_lt`: the product of the optimal
  overlaps is nondecreasing in the signal-to-noise ratio.
* `ProbabilityTheory.IsOptimalSpikeWishartOverlap.eq_sq_integral_of_lt_threshold` and
  `ProbabilityTheory.IsOptimalSpikeWishartOverlap.lt_mul_of_threshold_lt`: the optimal overlaps
  below and above the threshold.
* `ProbabilityTheory.tendsto_mmse_spikeWishart_of_lt_threshold`: below the threshold the optimal
  error tends to the error of the constant estimator.
* `ProbabilityTheory.exists_lt_forall_mmse_spikeWishart_le_of_threshold_lt`: above the threshold the
  optimal error stays below the error of the constant estimator, by a fixed amount.
* `ProbabilityTheory.spikeWishartThreshold_le`: for centred priors with variances `v₁, v₂ > 0` the
  threshold is at most `1 / (v₁ v₂ √α)`, and `ProbabilityTheory.spikeWishartThreshold_gaussianReal`:
  for Gaussian priors it is equal to this number.
* `ProbabilityTheory.spikeWishartThreshold_eq_zero`: the threshold is zero if one prior has a mean
  `≠ 0` and the other prior is not a Dirac measure.
* `ProbabilityTheory.spikeWishartThreshold_lt_top`: the threshold is finite if no prior is a Dirac
  measure.

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473, Equation (14) and Proposition 2.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

variable {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {lam α : ℝ}

namespace IsOptimalSpikeWishartOverlap

variable {q₁ q₂ q₁' q₂' : ℝ} (h₁ : Integrable (fun x => x ^ 2) μ₁)
  (h₂ : Integrable (fun x => x ^ 2) μ₂)
include h₁ h₂

/-- **The product of the optimal overlaps is nondecreasing in the signal-to-noise ratio.** This
holds for all optimal overlaps at two different signal-to-noise ratios, also where they are not
unique. -/
theorem mul_le_mul_of_lt (hα : 0 < α) (hlam : 0 ≤ lam) {lam' : ℝ} (h : lam < lam')
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂)
    (hq' : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam' α q₁' q₂') : q₁ * q₂ ≤ q₁' * q₂' := by
  have hlam' := hlam.trans h.le
  have e := spikeWishartRSFreeEntropy_add_mul_sub_le h₁ h₂ hlam hα.le hq hlam'
  have e' := spikeWishartRSFreeEntropy_add_mul_sub_le h₁ h₂ hlam' hα.le hq' hlam
  refine le_of_mul_le_mul_left ?_ (mul_pos hα (sub_pos.2 h))
  linear_combination 2 * e + 2 * e'

/-- The optimal overlaps are at least the squared means of the priors. -/
theorem sq_integral_le (hlam : 0 ≤ lam) (hα : 0 ≤ α)
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) :
    (∫ x, x ∂μ₁) ^ 2 ≤ q₁ ∧ (∫ x, x ∂μ₂) ^ 2 ≤ q₂ :=
  ⟨(sq_integral_le_scalarChannelOverlap h₁ (mul_nonneg hlam hq.right_nonneg)).trans_eq
      hq.left_eq.symm,
    (sq_integral_le_scalarChannelOverlap h₂ (mul_nonneg (mul_nonneg hlam hα)
      hq.left_nonneg)).trans_eq hq.right_eq.symm⟩

/-- If the product of the optimal overlaps is the product of the squared means, then each overlap is
the squared mean. This is also true if a mean is zero. -/
theorem eq_sq_integral_of_mul_eq (hlam : 0 ≤ lam) (hα : 0 ≤ α)
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂)
    (h : q₁ * q₂ = (∫ x, x ∂μ₁) ^ 2 * (∫ x, x ∂μ₂) ^ 2) :
    q₁ = (∫ x, x ∂μ₁) ^ 2 ∧ q₂ = (∫ x, x ∂μ₂) ^ 2 := by
  obtain ⟨b₁, b₂⟩ := hq.sq_integral_le h₁ h₂ hlam hα
  have key₁ (e : q₁ = 0) : q₂ = (∫ x, x ∂μ₂) ^ 2 := by
    rw [hq.right_eq, e, mul_zero, scalarChannelOverlap_zero]
  have key₂ (e : q₂ = 0) : q₁ = (∫ x, x ∂μ₁) ^ 2 := by
    rw [hq.left_eq, e, mul_zero, scalarChannelOverlap_zero]
  rcases b₁.eq_or_lt with e₁ | l₁
  · refine ⟨e₁.symm, ?_⟩
    rw [e₁] at h
    exact (mul_eq_mul_left_iff.1 h).elim id key₁
  · have e₂ : q₂ = 0 := by
      refine hq.right_nonneg.eq_or_lt.elim Eq.symm fun h0 => absurd h (ne_of_gt ?_)
      exact (mul_le_mul_of_nonneg_left b₂ (sq_nonneg _)).trans_lt (mul_lt_mul_of_pos_right l₁ h0)
    exact ⟨key₂ e₂, e₂.trans (b₂.trans_eq e₂ |>.antisymm (sq_nonneg _)).symm⟩

end IsOptimalSpikeWishartOverlap

/-- **The information-theoretic threshold of the spiked Wishart model**: the supremum of the
signal-to-noise ratios `lam > 0` for which there are optimal overlaps whose product is
`(E u)² (E v)²`. It is zero if there are none, and `∞` if this holds for all `lam`, for example if
one of the priors is the Dirac measure at zero. -/
noncomputable def spikeWishartThreshold (μ₁ μ₂ : Measure ℝ) (α : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {lam | 0 < lam ∧ ∃ q₁ q₂, IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂ ∧
    q₁ * q₂ = (∫ x, x ∂μ₁) ^ 2 * (∫ x, x ∂μ₂) ^ 2})

theorem spikeWishartThreshold_def (μ₁ μ₂ : Measure ℝ) (α : ℝ) :
    spikeWishartThreshold μ₁ μ₂ α =
      sSup (ENNReal.ofReal '' {lam | 0 < lam ∧ ∃ q₁ q₂,
        IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂ ∧
          q₁ * q₂ = (∫ x, x ∂μ₁) ^ 2 * (∫ x, x ∂μ₂) ^ 2}) :=
  (rfl)

section Threshold

variable {q₁ q₂ : ℝ} (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂)
include h₁ h₂

/-- **Below the threshold the optimal overlaps are the squared means of the priors.** -/
theorem IsOptimalSpikeWishartOverlap.eq_sq_integral_of_lt_threshold (hα : 0 < α) (hlam : 0 ≤ lam)
    (h : ENNReal.ofReal lam < spikeWishartThreshold μ₁ μ₂ α)
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) :
    q₁ = (∫ x, x ∂μ₁) ^ 2 ∧ q₂ = (∫ x, x ∂μ₂) ^ 2 := by
  rw [spikeWishartThreshold_def] at h
  obtain ⟨_, ⟨lam', ⟨h0, p₁, p₂, hp, e⟩, rfl⟩, hlt⟩ := lt_sSup_iff.1 h
  obtain ⟨b₁, b₂⟩ := hq.sq_integral_le h₁ h₂ hlam hα.le
  exact hq.eq_sq_integral_of_mul_eq h₁ h₂ hlam hα.le
    (((hq.mul_le_mul_of_lt h₁ h₂ hα hlam ((ENNReal.ofReal_lt_ofReal_iff h0).1 hlt) hp).trans_eq
      e).antisymm (mul_le_mul b₁ b₂ (sq_nonneg _) hq.left_nonneg))

/-- **Above the threshold the product of the optimal overlaps is larger than the product of the
squared means.** -/
theorem IsOptimalSpikeWishartOverlap.lt_mul_of_threshold_lt (hα : 0 ≤ α) (hlam : 0 < lam)
    (h : spikeWishartThreshold μ₁ μ₂ α < ENNReal.ofReal lam)
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) :
    (∫ x, x ∂μ₁) ^ 2 * (∫ x, x ∂μ₂) ^ 2 < q₁ * q₂ := by
  obtain ⟨b₁, b₂⟩ := hq.sq_integral_le h₁ h₂ hlam.le hα
  refine (mul_le_mul b₁ b₂ (sq_nonneg _) hq.left_nonneg).lt_of_ne fun e => h.not_ge ?_
  rw [spikeWishartThreshold_def]
  exact le_sSup (mem_image_of_mem _ ⟨hlam, q₁, q₂, hq, e.symm⟩)

/-- Below the threshold the replica-symmetric formula is differentiable in the signal-to-noise
ratio. -/
theorem differentiableAt_spikeWishartRSFreeEntropy_of_lt_threshold (hα : 0 < α) (hlam : 0 < lam)
    (h : ENNReal.ofReal lam < spikeWishartThreshold μ₁ μ₂ α) :
    DifferentiableAt ℝ (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) lam := by
  obtain ⟨p₁, p₂, hp⟩ := exists_isOptimalSpikeWishartOverlap h₁ h₂ hlam.le hα.le
  refine (differentiableAt_spikeWishartRSFreeEntropy_iff h₁ h₂ hlam hα).2
    ⟨(p₁, p₂), hp, fun q hq => ?_⟩
  obtain ⟨e₁, e₂⟩ := hp.eq_sq_integral_of_lt_threshold h₁ h₂ hα hlam.le h
  obtain ⟨e₁', e₂'⟩ := hq.eq_sq_integral_of_lt_threshold h₁ h₂ hα hlam.le h
  exact Prod.ext (e₁'.trans e₁.symm) (e₂'.trans e₂.symm)

section Error

variable {κ : Type*} {l : Filter κ} {ι₁ ι₂ : κ → Type*} [∀ i, Fintype (ι₁ i)]
  [∀ i, Fintype (ι₂ i)] [∀ i, Nonempty (ι₂ i)]

/-- **Below the threshold no estimator is better than the constant one**, in the limit of large
matrices: for priors with finite second moments, `|ι₁ i| → ∞` and `|ι₁ i| / |ι₂ i| → α > 0`, the
mean square error per entry of the posterior mean of `u v^T` tends to
`E[u²] E[v²] - (E u)² (E v)²`. This holds for every `lam > 0` below the threshold. -/
theorem tendsto_mmse_spikeWishart_of_lt_threshold (hα : 0 < α) (hlam : 0 < lam)
    (h : ENNReal.ofReal lam < spikeWishartThreshold μ₁ μ₂ α)
    (hlim : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => ((Fintype.card (ι₁ i) : ℝ) * Fintype.card (ι₂ i))⁻¹ * ∑ k : ι₁ i × ι₂ i,
      ∫ p, (p.1.1 k.1 * p.1.2 k.2 - separableMean
          ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂))
          (fun _ => √(lam / Fintype.card (ι₂ i))) (fun k x => x.1 k.1 * x.2 k.2) p.1 p.2 k) ^ 2
        ∂((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)).prod
          (Measure.pi fun _ => gaussianReal 0 1)) l
      (𝓝 ((∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) - (∫ x, x ∂μ₁) ^ 2 * (∫ x, x ∂μ₂) ^ 2)) := by
  obtain ⟨p₁, p₂, hp⟩ := exists_isOptimalSpikeWishartOverlap h₁ h₂ hlam.le hα.le
  obtain ⟨e₁, e₂⟩ := hp.eq_sq_integral_of_lt_threshold h₁ h₂ hα hlam.le h
  rw [← e₁, ← e₂]
  exact tendsto_mmse_spikeWishart h₁ h₂ hlam hα hlim hcard
    (differentiableAt_spikeWishartRSFreeEntropy_of_lt_threshold h₁ h₂ hα hlam h) hp

/-- **Above the threshold the posterior mean is better than the constant estimator**, for every
`lam`: for priors with finite second moments, `|ι₁ i| → ∞` and `|ι₁ i| / |ι₂ i| → α > 0`, the mean
square error per entry of the posterior mean of `u v^T` is eventually at most a number `c` below
`E[u²] E[v²] - (E u)² (E v)²`. -/
theorem exists_lt_forall_mmse_spikeWishart_le_of_threshold_lt (hα : 0 < α)
    (h : spikeWishartThreshold μ₁ μ₂ α < ENNReal.ofReal lam)
    (hlim : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    ∃ c < (∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) - (∫ x, x ∂μ₁) ^ 2 * (∫ x, x ∂μ₂) ^ 2,
      ∀ᶠ i in l, ((Fintype.card (ι₁ i) : ℝ) * Fintype.card (ι₂ i))⁻¹ * ∑ k : ι₁ i × ι₂ i,
        ∫ p, (p.1.1 k.1 * p.1.2 k.2 - separableMean
            ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂))
            (fun _ => √(lam / Fintype.card (ι₂ i))) (fun k x => x.1 k.1 * x.2 k.2) p.1 p.2 k) ^ 2
          ∂((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)).prod
            (Measure.pi fun _ => gaussianReal 0 1) ≤ c := by
  -- a smaller signal-to-noise ratio above the threshold, at which the limit of the error is known
  obtain ⟨y, ⟨hy0, hylam, hy⟩, hdiff⟩ : ∃ y, (0 < y ∧ y < lam ∧
      spikeWishartThreshold μ₁ μ₂ α < ENNReal.ofReal y) ∧
      DifferentiableAt ℝ (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) y := by
    obtain ⟨y, hy, hty, hyl⟩ := ((countable_not_differentiableAt_spikeWishartRSFreeEntropy h₁ h₂
      hα.le).dense_compl ℝ).exists_between ((ENNReal.lt_ofReal_iff_toReal_lt h.ne_top).1 h)
    have hy0 := ENNReal.toReal_nonneg.trans_lt hty
    exact ⟨y, ⟨hy0, hyl, (ENNReal.lt_ofReal_iff_toReal_lt h.ne_top).2 hty⟩,
      not_not.1 fun hd => hy ⟨hy0, hd⟩⟩
  obtain ⟨p₁, p₂, hp⟩ := exists_isOptimalSpikeWishartOverlap h₁ h₂ hy0.le hα.le
  obtain ⟨c, hc, hc'⟩ := exists_between (sub_lt_sub_left
    (hp.lt_mul_of_threshold_lt h₁ h₂ hα.le hy0 hy) ((∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂))
  refine ⟨c, hc', ((tendsto_mmse_spikeWishart h₁ h₂ hy0 hα hlim hcard hdiff hp).eventually_lt_const
    hc).mono fun i hi => le_trans ?_ hi.le⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  simp only [separableMean_def]
  refine integral_sq_sub_separablePosterior_anti (fun k => by fun_prop) (fun _ => ?_) (by fun_prop)
    (memLp_two_mul_prod_pi h₁ h₂ k)
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right hylam.le (Nat.cast_nonneg _))

end Error

end Threshold

/-! ### The value of the threshold -/

/-- **The threshold is zero if one prior has a mean `≠ 0` and the other has a positive variance.**
So at every signal-to-noise ratio the observation gives a better estimator than the constant one. -/
theorem spikeWishartThreshold_eq_zero (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) (hα : 0 < α)
    (h : ∫ x, x ∂μ₁ ≠ 0 ∧ 0 < Var[fun x => x; μ₂] ∨ ∫ x, x ∂μ₂ ≠ 0 ∧ 0 < Var[fun x => x; μ₁]) :
    spikeWishartThreshold μ₁ μ₂ α = 0 := by
  have key {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ)
      (hv : 0 < Var[fun x => x; μ]) {s : ℝ} (hs : 0 < s) :
      (∫ x, x ∂μ) ^ 2 < scalarChannelOverlap μ s :=
    (lt_add_of_pos_right _ (by positivity)).trans_le
      (sq_integral_add_le_scalarChannelOverlap h2 hs.le)
  rw [spikeWishartThreshold_def]
  refine le_bot_iff.1 (sSup_le (forall_mem_image.2 fun lam ⟨hlam, q₁, q₂, hq, e⟩ => ?_))
  obtain ⟨e₁, e₂⟩ := hq.eq_sq_integral_of_mul_eq h₁ h₂ hlam.le hα.le e
  rcases h with ⟨hm, hv⟩ | ⟨hm, hv⟩
  · have hq₁ : 0 < q₁ := e₁ ▸ sq_pos_of_ne_zero hm
    exact absurd (e₂.symm.trans hq.right_eq) (key h₂ hv (by positivity)).ne
  · have hq₂ : 0 < q₂ := e₂ ▸ sq_pos_of_ne_zero hm
    exact absurd (e₁.symm.trans hq.left_eq) (key h₁ hv (by positivity)).ne

section Centred

/-- For `a k² > 1` there is `x ∈ (0, 1)` with `a (k x - log (1 + k x)) + (log (1 - x) + x) > 0`: to
second order in `x` the left side is `(a k² - 1) x² / 2`. -/
private theorem exists_mul_sub_log_add_log_add_pos {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (h : 1 < a * k ^ 2) :
    ∃ x ∈ Ioo (0 : ℝ) 1, 0 < a * (k * x - log (1 + k * x)) + (log (1 - x) + x) := by
  have hd : 0 < a * k ^ 2 + k := by positivity
  set δ := (a * k ^ 2 - 1) / (a * k ^ 2 + k) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 h) hd
  have hδ1 : δ < 1 := (div_lt_one hd).2 (by linarith only [hk])
  refine ⟨δ, ⟨hδ0, hδ1⟩, ?_⟩
  have h1 {x : ℝ} (hx : x ∈ Icc 0 δ) : 0 < 1 + k * x := by
    linarith only [mul_nonneg hk.le hx.1]
  have h2 {x : ℝ} (hx : x ∈ Icc 0 δ) : 0 < 1 - x := sub_pos.2 (hx.2.trans_lt hδ1)
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 δ)
    (f := fun x => a * (k * x - log (1 + k * x)) + (log (1 - x) + x))
    (f' := fun x => a * (k - k / (1 + k * x)) + (-1 / (1 - x) + 1)) ?_ (fun x hx => ?_)
    fun x hx => ?_
  · simpa using hmono (left_mem_Icc.2 hδ0.le) (right_mem_Icc.2 hδ0.le) hδ0
  · exact (continuousOn_const.mul ((by fun_prop : Continuous fun x : ℝ => k * x).continuousOn.sub
      ((by fun_prop : Continuous fun x : ℝ => 1 + k * x).continuousOn.log fun x hx =>
        (h1 hx).ne'))).add (((by fun_prop : Continuous fun x : ℝ => 1 - x).continuousOn.log
          fun x hx => (h2 hx).ne').add continuousOn_id)
  · have hx' := interior_subset hx
    have e1 := ((hasDerivAt_id' x).const_mul k)
    have e2 := (e1.const_add 1).log (h1 hx').ne'
    have e3 := ((hasDerivAt_id' x).const_sub 1).log (h2 hx').ne'
    rw [mul_one] at e1 e2
    exact (((e1.sub e2).const_mul a).add (e3.add (hasDerivAt_id' x))).hasDerivWithinAt
  · have hx' := interior_subset hx
    rw [interior_Icc] at hx
    have hx2 := (lt_div_iff₀ hd).1 hx.2
    have e : a * (k - k / (1 + k * x)) + (-1 / (1 - x) + 1) =
        x * (a * k ^ 2 - 1 - x * (a * k ^ 2 + k)) / ((1 + k * x) * (1 - x)) := by
      have := (h1 hx').ne'
      have := (h2 hx').ne'
      field_simp
      ring
    rw [e]
    exact div_pos (mul_pos hx.1 (sub_pos.2 hx2)) (mul_pos (h1 hx') (h2 hx'))

variable (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂)
  (m₁ : ∫ x, x ∂μ₁ = 0) (m₂ : ∫ x, x ∂μ₂ = 0)
include h₁ h₂ m₁ m₂

/-- **The replica-symmetric formula is positive above the spectral threshold**: for centred priors
with variances `v₁` and `v₂` it is positive if `α (lam v₁ v₂)² > 1`. -/
theorem spikeWishartRSFreeEntropy_pos (hlam : 0 < lam) (hα : 0 < α)
    (h : 1 < α * (lam * Var[fun x => x; μ₁] * Var[fun x => x; μ₂]) ^ 2) :
    0 < spikeWishartRSFreeEntropy μ₁ μ₂ lam α := by
  set v₁ := Var[fun x => x; μ₁] with hv₁
  set v₂ := Var[fun x => x; μ₂] with hv₂
  have p₁ : 0 < v₁ := (variance_nonneg _ _).lt_of_ne' fun h0 => by
    rw [hv₁.trans h0] at h
    norm_num at h
  have p₂ : 0 < v₂ := (variance_nonneg _ _).lt_of_ne' fun h0 => by
    rw [hv₂.trans h0] at h
    norm_num at h
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := exists_mul_sub_log_add_log_add_pos hα (by positivity) h
  have hx1' := sub_pos.2 hx1
  have key := mul_add_le_spikeWishartRSFreeEntropy h₁ h₂ hlam.le hα.le (q := v₂ * x)
    (m := (log (1 - x) + x) / 2) (by positivity) fun t ht => by
      have hd : 0 < 1 + t * v₂ := by positivity [ht.1]
      have b := sub_log_div_two_le_scalarChannelFreeEntropy h₂ ht.1
      have l := log_le_sub_one_of_pos (mul_pos hd hx1')
      rw [log_mul hd.ne' hx1'.ne'] at l
      rw [m₂, ← hv₂] at b
      linear_combination b + l / 2
  have b := mul_le_mul_of_nonneg_left (sub_log_div_two_le_scalarChannelFreeEntropy h₁
    (mul_nonneg hlam.le (mul_nonneg p₂.le hx0.le))) hα.le
  rw [m₁, ← hv₁] at b
  refine lt_of_lt_of_le (half_pos hx) (le_trans (le_of_eq ?_) ((add_le_add_left b _).trans key))
  ring_nf

/-- **The threshold is at most the spectral threshold**: for centred priors with variances
`v₁, v₂ > 0` the information-theoretic threshold of the spiked Wishart model is at most
`1 / (v₁ v₂ √α)`. -/
theorem spikeWishartThreshold_le (hα : 0 < α) (p₁ : 0 < Var[fun x => x; μ₁])
    (p₂ : 0 < Var[fun x => x; μ₂]) :
    spikeWishartThreshold μ₁ μ₂ α ≤
      ENNReal.ofReal (1 / (Var[fun x => x; μ₁] * Var[fun x => x; μ₂] * √α)) := by
  rw [spikeWishartThreshold_def]
  refine sSup_le (forall_mem_image.2 fun lam ⟨hlam, q₁, q₂, hq, e⟩ => ENNReal.ofReal_le_ofReal ?_)
  have hF : spikeWishartRSFreeEntropy μ₁ μ₂ lam α = 0 := by
    obtain ⟨e₁, e₂⟩ := hq.eq_sq_integral_of_mul_eq h₁ h₂ hlam.le hα.le e
    rw [m₁, zero_pow two_ne_zero] at e₁
    rw [m₂, zero_pow two_ne_zero] at e₂
    simp [hq.formula_eq, e₁, e₂, scalarChannelFreeEntropy_zero]
  have h := not_lt.1 fun h => (spikeWishartRSFreeEntropy_pos h₁ h₂ m₁ m₂ hlam hα h).ne' hF
  rw [le_div_iff₀ (by positivity)]
  refine (sq_le_one_iff₀ (by positivity)).1 (le_trans (le_of_eq ?_) h)
  simp only [mul_pow, sq_sqrt hα.le]
  ring

end Centred

/-- **The threshold is finite** if both priors have positive variances. -/
theorem spikeWishartThreshold_lt_top (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) (hα : 0 < α) (p₁ : 0 < Var[fun x => x; μ₁])
    (p₂ : 0 < Var[fun x => x; μ₂]) : spikeWishartThreshold μ₁ μ₂ α < ∞ := by
  by_cases m₁ : ∫ x, x ∂μ₁ = 0
  · by_cases m₂ : ∫ x, x ∂μ₂ = 0
    · exact (spikeWishartThreshold_le h₁ h₂ m₁ m₂ hα p₁ p₂).trans_lt ENNReal.ofReal_lt_top
    · exact (spikeWishartThreshold_eq_zero h₁ h₂ hα (.inr ⟨m₂, p₁⟩)).trans_lt ENNReal.zero_lt_top
  · exact (spikeWishartThreshold_eq_zero h₁ h₂ hα (.inl ⟨m₁, p₂⟩)).trans_lt ENNReal.zero_lt_top

/-- **The threshold for centred Gaussian priors** with variances `v₁, v₂ > 0` is
`1 / (v₁ v₂ √α)`. -/
theorem spikeWishartThreshold_gaussianReal {v₁ v₂ : ℝ≥0} (p₁ : 0 < v₁) (p₂ : 0 < v₂) (hα : 0 < α) :
    spikeWishartThreshold (gaussianReal 0 v₁) (gaussianReal 0 v₂) α =
      ENNReal.ofReal (1 / (v₁ * v₂ * √α)) := by
  have h (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  refine le_antisymm ?_ (le_of_not_gt fun hlt => ?_)
  · simpa only [variance_fun_id_gaussianReal] using spikeWishartThreshold_le (h v₁) (h v₂)
      integral_id_gaussianReal integral_id_gaussianReal hα (by simpa using p₁) (by simpa using p₂)
  obtain ⟨d, hd, hd'⟩ := exists_between hlt
  have hdt := hd'.ne_top
  have hlam : 0 < d.toReal := ENNReal.toReal_pos (zero_le.trans_lt hd).ne' hdt
  rw [← ENNReal.ofReal_toReal hdt] at hd hd'
  replace hd' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le).1 hd'
  obtain ⟨q₁, q₂, hq⟩ := exists_isOptimalSpikeWishartOverlap (h v₁) (h v₂) hlam.le hα.le
  have hpos := hq.lt_mul_of_threshold_lt (h v₁) (h v₂) hα.le hlam hd
  simp only [integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hpos
  have b₁ : q₁ ≤ d.toReal * q₂ * v₁ ^ 2 := by
    have h0 : 0 ≤ d.toReal * q₂ := mul_nonneg hlam.le hq.right_nonneg
    rw [hq.left_eq.trans (scalarChannelOverlap_gaussianReal v₁ h0)]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have b₂ : q₂ ≤ d.toReal * α * q₁ * v₂ ^ 2 := by
    have h0 : 0 ≤ d.toReal * α * q₁ := mul_nonneg (by positivity) hq.left_nonneg
    rw [hq.right_eq.trans (scalarChannelOverlap_gaussianReal v₂ h0)]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have hq₁ : 0 < q₁ := hq.left_nonneg.lt_of_ne' fun h0 => by simp [h0] at hpos
  rw [lt_div_iff₀ (by positivity)] at hd'
  have hsq := (sq_lt_one_iff₀ (by positivity)).2 hd'
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hα.le] at hsq
  have h3 := b₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b₂ hlam.le)
    (sq_nonneg (v₁ : ℝ)))
  linarith only [h3, mul_lt_mul_of_pos_right hsq hq₁]

end ProbabilityTheory
