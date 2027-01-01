/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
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

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473, Equation (14) and Proposition 2.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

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

end ProbabilityTheory
