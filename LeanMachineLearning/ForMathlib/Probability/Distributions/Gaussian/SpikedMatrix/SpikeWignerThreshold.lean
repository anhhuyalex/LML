/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.LinearEstimatorBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeOverlapLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikePhaseTransition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeReplicaPotential
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The information-theoretic threshold of the spiked Wigner model

Let `Y = √(lam / N) x x^T + Z` be the observation of the spiked Wigner model, where `x` has
independent entries with the law `μ`. Without the observation, the overlap of a sample of the prior
with `x` is about `(E x)²`. This file defines the critical signal-to-noise ratio, above which the
overlap of a posterior sample with `x` is larger in the limit `N → ∞`.

Every maximizer `m` of the replica-symmetric potential satisfies `m ≥ (E x)²`, and the maximizers
are nondecreasing in `lam`. Below the threshold `(E x)²` is the unique maximizer.

## Main results

* `ProbabilityTheory.spikeWignerThreshold`: the threshold.
* `ProbabilityTheory.eq_sq_integral_of_isMaxOn_of_lt_spikeWignerThreshold` and
  `ProbabilityTheory.sq_integral_lt_of_isMaxOn_of_spikeWignerThreshold_lt`: the maximizers below and
  above the threshold.
* `ProbabilityTheory.tendsto_sq_overlap_of_lt_spikeWignerThreshold`: below the threshold the second
  moment of the overlap tends to `(E x)⁴`.
* `ProbabilityTheory.exists_lt_eventually_sq_overlap_of_spikeWignerThreshold_lt`: above the
  threshold it stays above a number larger than `(E x)⁴`, without exceptional values of `lam`.
* `ProbabilityTheory.spikeWignerThreshold_le`: the threshold is at most `1 / v²`, where `v > 0` is
  the variance of the prior, and it is zero if also the mean is not zero
  (`ProbabilityTheory.spikeWignerThreshold_eq_zero`).
* `ProbabilityTheory.spikeWignerThreshold_gaussianReal`,
  `ProbabilityTheory.spikeWignerThreshold_rademacherMeasure`: for centred Gaussian priors and for
  signs the threshold is equal to `1 / v²`.

## References

* M. Lelarge and L. Miolane, *Fundamental limits of symmetric low-rank matrix estimation*,
  Probab. Theory Related Fields 173 (2019).
* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Exercises 8.1, 8.2.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- **The information-theoretic threshold of the spiked Wigner model**: the supremum of the
signal-to-noise ratios `lam > 0` for which the squared mean `(E x)²` of the prior maximizes the
replica-symmetric potential over `[0, ∞)`. It is zero if there are none, and `∞` if this holds for
all `lam`, for example if the prior is a Dirac measure. -/
noncomputable def spikeWignerThreshold (μ : Measure ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {lam | 0 < lam ∧
    IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) ((∫ x, x ∂μ) ^ 2)})

theorem spikeWignerThreshold_def (μ : Measure ℝ) :
    spikeWignerThreshold μ = sSup (ENNReal.ofReal '' {lam | 0 < lam ∧
      IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) ((∫ x, x ∂μ) ^ 2)}) :=
  (rfl)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam m : ℝ}

section Maximizers

variable (h2 : Integrable (fun x => x ^ 2) μ)
include h2

/-- Every maximizer of the replica-symmetric potential is at least the squared mean of the prior. -/
theorem sq_integral_le_of_isMaxOn_spikeRSFreeEntropy (hlam : 0 < lam) (hm : 0 ≤ m)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) m) : (∫ x, x ∂μ) ^ 2 ≤ m :=
  (sq_integral_le_scalarChannelOverlap h2 (mul_nonneg hlam.le hm)).trans_eq
    (scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm (scalarChannelOverlap_nonneg _ _) hmax)

/-- **Below the threshold the squared mean of the prior is the only maximizer.** -/
theorem eq_sq_integral_of_isMaxOn_of_lt_spikeWignerThreshold (hlam : 0 < lam)
    (h : ENNReal.ofReal lam < spikeWignerThreshold μ) (hm : 0 ≤ m)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) m) : m = (∫ x, x ∂μ) ^ 2 := by
  rw [spikeWignerThreshold_def] at h
  obtain ⟨_, ⟨lam', ⟨h0, hmax'⟩, rfl⟩, hlt⟩ := lt_sSup_iff.1 h
  exact (le_of_isMaxOn_spikeRSFreeEntropy_of_lt h2 hlam ((ENNReal.ofReal_lt_ofReal_iff h0).1 hlt)
    hm hmax (sq_nonneg _) hmax').antisymm
      (sq_integral_le_of_isMaxOn_spikeRSFreeEntropy h2 hlam hm hmax)

/-- **Above the threshold every maximizer is larger than the squared mean of the prior.** -/
theorem sq_integral_lt_of_isMaxOn_of_spikeWignerThreshold_lt (hlam : 0 < lam)
    (h : spikeWignerThreshold μ < ENNReal.ofReal lam) (hm : 0 ≤ m)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) m) : (∫ x, x ∂μ) ^ 2 < m := by
  refine (sq_integral_le_of_isMaxOn_spikeRSFreeEntropy h2 hlam hm hmax).lt_of_ne fun e =>
    h.not_ge ?_
  subst e
  rw [spikeWignerThreshold_def]
  exact le_sSup (mem_image_of_mem _ ⟨hlam, hmax⟩)

/-- There is a maximizer of the replica-symmetric potential over `[0, ∞)`. -/
private theorem exists_isMaxOn_Ici (hlam : 0 < lam) :
    ∃ m, 0 ≤ m ∧ IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) m := by
  obtain ⟨m, hm⟩ := exists_isMaxOn_spikeRSFreeEntropy h2
    (integral_nonneg (μ := μ) fun x => sq_nonneg x) hlam.le
  exact ⟨m, (isMaxOn_Ici_spikeRSFreeEntropy_iff h2 le_rfl hlam).2 hm⟩

end Maximizers

section Overlap

variable (h4 : Integrable (fun x => x ^ 4) μ)
include h4

/-- **Below the threshold the observation does not improve the overlap**: for a prior with a finite
fourth moment the second moment of the overlap tends to `(E x)⁴`, for every `lam > 0` below the
threshold. -/
theorem tendsto_sq_overlap_of_lt_spikeWignerThreshold (hlam : 0 < lam)
    (h : ENNReal.ofReal lam < spikeWignerThreshold μ) :
    Tendsto (fun N : ℕ => quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ)
        (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
        (fun p x => ((∑ i, p.1 i * x i) / (N + 1 : ℕ)) ^ 2)) atTop (𝓝 ((∫ x, x ∂μ) ^ 4)) := by
  have h2 := integrable_sq_of_integrable_pow_four h4
  have huniq {t : ℝ} (ht : t ∈ Icc 0 (∫ x, x ^ 2 ∂μ) ∧
      IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (∫ x, x ^ 2 ∂μ)) t) : t = (∫ x, x ∂μ) ^ 2 := by
    have h' := (isMaxOn_Ici_spikeRSFreeEntropy_iff h2 le_rfl hlam).2 ht
    exact eq_sq_integral_of_isMaxOn_of_lt_spikeWignerThreshold h2 hlam h h'.1 h'.2
  obtain ⟨m, hm, hmax⟩ := exists_isMaxOn_spikeRSFreeEntropy h2
    (integral_nonneg (μ := μ) fun x => sq_nonneg x) hlam.le
  have hlim := tendsto_quenchedPosterior_sq_overlap_spikeWigner h4 le_rfl hlam
    ((differentiableAt_sSup_spikeRSFreeEntropy_iff h2 le_rfl hlam).2
      ⟨m, ⟨hm, hmax⟩, fun t ht => (huniq ht).trans (huniq ⟨hm, hmax⟩).symm⟩) hm hmax
  rwa [huniq ⟨hm, hmax⟩, ← pow_mul] at hlim

/-- **Above the threshold the observation improves the overlap**, for every `lam`: for a prior with
a finite fourth moment the second moment of the overlap is eventually larger than a number
`c > (E x)⁴`. -/
theorem exists_lt_eventually_sq_overlap_of_spikeWignerThreshold_lt
    (h : spikeWignerThreshold μ < ENNReal.ofReal lam) :
    ∃ c > (∫ x, x ∂μ) ^ 4, ∀ᶠ N : ℕ in atTop,
      c < quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ) (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => x p.val.1 * x p.val.2)
        (fun p x => ((∑ i, p.1 i * x i) / (N + 1 : ℕ)) ^ 2) := by
  have h2 := integrable_sq_of_integrable_pow_four h4
  have ht := h.ne_top
  obtain ⟨y, hy, hylam⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt ht).1 h)
  have hy0 := ENNReal.toReal_nonneg.trans_lt hy
  obtain ⟨m, hm, hmax⟩ := exists_isMaxOn_Ici h2 hy0
  have hlt := sq_integral_lt_of_isMaxOn_of_spikeWignerThreshold_lt h2 hy0
    ((ENNReal.lt_ofReal_iff_toReal_lt ht).2 hy) hm hmax
  obtain ⟨c, hc, hc'⟩ := exists_between (pow_lt_pow_left₀ hlt (sq_nonneg _) two_ne_zero)
  exact ⟨c, by rwa [← pow_mul] at hc,
    eventually_lt_quenchedPosterior_sq_overlap_spikeWigner h4 hy0 hylam hm hmax hc'⟩

end Overlap

/-! ### The value of the threshold -/

/-- **The threshold is zero if the prior has a mean `≠ 0` and a positive variance.** -/
theorem spikeWignerThreshold_eq_zero (h2 : Integrable (fun x => x ^ 2) μ) (hm : ∫ x, x ∂μ ≠ 0)
    (hv : 0 < Var[fun x => x; μ]) : spikeWignerThreshold μ = 0 := by
  rw [spikeWignerThreshold_def]
  refine le_bot_iff.1 (sSup_le (forall_mem_image.2 fun lam ⟨hlam, hmax⟩ => ?_))
  have hs := mul_pos hlam (sq_pos_of_ne_zero hm)
  have h := sq_integral_add_le_scalarChannelOverlap h2 hs.le
  rw [scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam (sq_nonneg _)
    (scalarChannelOverlap_nonneg _ _) hmax] at h
  exact absurd h (lt_add_of_pos_right _ (by positivity)).not_ge

/-- **The threshold is at most the spectral threshold** `1 / v²`, where `v > 0` is the variance of
the prior. -/
theorem spikeWignerThreshold_le (h2 : Integrable (fun x => x ^ 2) μ)
    (hv : 0 < Var[fun x => x; μ]) :
    spikeWignerThreshold μ ≤ ENNReal.ofReal (1 / Var[fun x => x; μ] ^ 2) := by
  by_cases hm : ∫ x, x ∂μ = 0
  swap
  · exact (spikeWignerThreshold_eq_zero h2 hm hv).trans_le zero_le
  rw [spikeWignerThreshold_def]
  refine sSup_le (forall_mem_image.2 fun lam ⟨hlam, hmax⟩ => ENNReal.ofReal_le_ofReal ?_)
  rw [le_div_iff₀ (by positivity)]
  refine not_lt.1 fun h => ?_
  have h' := (isMaxOn_Ici_spikeRSFreeEntropy_iff h2 le_rfl hlam).1 ⟨sq_nonneg _, hmax⟩
  have h0 := pos_of_isMaxOn_spikeRSFreeEntropy_of_one_lt h2 le_rfl hlam h h'.1 h'.2
  simp [hm] at h0

/-- If the prior is centred and zero is the only solution `m ≥ 0` of `q(lam m) = m`, then `lam` is
at most the threshold. -/
theorem ofReal_le_spikeWignerThreshold (h2 : Integrable (fun x => x ^ 2) μ)
    (hm : ∫ x, x ∂μ = 0) (hlam : 0 < lam)
    (h : ∀ m, 0 ≤ m → scalarChannelOverlap μ (lam * m) = m → m = 0) :
    ENNReal.ofReal lam ≤ spikeWignerThreshold μ := by
  obtain ⟨m, hm0, hmax⟩ := exists_isMaxOn_Ici h2 hlam
  obtain rfl := h m hm0 (scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm0
    (scalarChannelOverlap_nonneg _ _) hmax)
  rw [spikeWignerThreshold_def]
  exact le_sSup (mem_image_of_mem _ ⟨hlam, by rwa [hm, zero_pow two_ne_zero]⟩)

/-- **The threshold for the prior `N(0, v)`** with `v > 0` is `1 / v²`. -/
theorem spikeWignerThreshold_gaussianReal {v : ℝ≥0} (hv : 0 < v) :
    spikeWignerThreshold (gaussianReal 0 v) = ENNReal.ofReal (1 / (v : ℝ) ^ 2) := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hv' : (0 : ℝ) < v := hv
  refine le_antisymm ?_ (ofReal_le_spikeWignerThreshold h2 integral_id_gaussianReal (by positivity)
    fun m hm h => ?_)
  · simpa only [variance_fun_id_gaussianReal] using spikeWignerThreshold_le h2 (by simpa using hv)
  rw [scalarChannelOverlap_gaussianReal v (by positivity), div_eq_iff (by positivity)] at h
  have h' : m ^ 2 * (1 / v) = 0 := by
    field_simp at h ⊢
    linarith only [h]
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero_iff_right (by positivity)).1 h')

/-- **The threshold for signs `±1` with equal probability** is `1`. -/
theorem spikeWignerThreshold_rademacherMeasure :
    spikeWignerThreshold TauCeti.Probability.rademacherMeasure = 1 := by
  have h2 := TauCeti.integrable_pow_of_ae_abs_le
    TauCeti.Probability.ae_abs_le_one_rademacherMeasure 2
  have hv : Var[fun x : ℝ => x; TauCeti.Probability.rademacherMeasure] = 1 :=
    TauCeti.Probability.variance_id_rademacherMeasure
  refine le_antisymm ?_ ?_
  · simpa [hv] using spikeWignerThreshold_le h2 (by rw [hv]; exact one_pos)
  · rw [← ENNReal.ofReal_one]
    exact ofReal_le_spikeWignerThreshold h2 TauCeti.Probability.integral_id_rademacherMeasure
      one_pos fun m hm h => rademacher_selfConsistent_eq_zero_of_le_one zero_le_one le_rfl hm h.symm

end ProbabilityTheory
