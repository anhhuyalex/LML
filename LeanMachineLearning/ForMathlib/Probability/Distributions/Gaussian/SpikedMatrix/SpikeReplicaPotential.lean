/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.ForMathlib.Analysis.Convex.Legendre
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.LinearEstimatorBound

/-!
# The replica-symmetric potential of the spiked Wigner model

Let `Φ(m) = Φ_den(lam m) - lam m² / 4` be the replica-symmetric free entropy of the spiked Wigner
model, and let `q` be the overlap of the scalar Gaussian channel. The prior `μ` has a finite second
moment. This file studies the function `Φ` on `[0, ∞)`; the limit of the matrix model is in
`SpikePhaseTransition.lean`.

The main tool is the inequality `Φ(m) + lam / 4 * (q(lam m) - m)² ≤ Φ(q(lam m))`: a step
`m ↦ q(lam m)` of state evolution increases the potential. It follows from the supporting line of
the scalar free entropy at `lam m`. As `q ≤ E X²`, the supremum of `Φ` over `[0, K]` is the same for
every `K ≥ E X²`, and every maximizer is a fixed point of state evolution. No case distinction is
needed at the end points of the interval.

## Main results

* `ProbabilityTheory.spikeRSFreeEntropy_add_sq_le`: a step of state evolution increases the
  potential.
* `ProbabilityTheory.sSup_spikeRSFreeEntropy_Ici_eq`: the supremum over `[0, ∞)` is the one over
  `[0, K]`.
* `ProbabilityTheory.scalarChannelOverlap_eq_self_of_isMaxOn`,
  `ProbabilityTheory.eq_second_moment_sub_mmse_of_isMaxOn`: the self-consistent equation at every
  maximizer.
* `ProbabilityTheory.le_of_isMaxOn_spikeRSFreeEntropy_of_lt`: the maximizers are nondecreasing in
  the signal-to-noise ratio.
* `ProbabilityTheory.hasDerivAt_sSup_spikeRSFreeEntropy`,
  `ProbabilityTheory.differentiableAt_sSup_spikeRSFreeEntropy_iff`: the supremum is differentiable
  in `lam` if and only if the maximizer is unique.
* `ProbabilityTheory.convexOn_sSup_spikeRSFreeEntropy`,
  `ProbabilityTheory.countable_not_differentiableAt_sSup_spikeRSFreeEntropy`: the supremum is convex
  in `lam`, so it is differentiable for all but countably many `lam`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Section 8.4.
* M. Lelarge and L. Miolane, *Fundamental limits of symmetric low-rank matrix estimation*,
  Probab. Theory Related Fields 173 (2019).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ)
  {lam m K : ℝ}
include h2

/-! ### The potential at a fixed signal-to-noise ratio -/

/-- Continuity of `m ↦ spikeRSFreeEntropy μ lam m` on `[0, ∞)`. -/
theorem continuousOn_spikeRSFreeEntropy (hlam : 0 ≤ lam) :
    ContinuousOn (spikeRSFreeEntropy μ lam) (Ici 0) := by
  have h1 : ContinuousOn (fun m => scalarChannelFreeEntropy μ (lam * m)) (Ici 0) :=
    (continuousOn_scalarChannelFreeEntropy h2).comp (by fun_prop) fun m hm => mul_nonneg hlam hm
  exact h1.sub (by fun_prop)

/-- The replica-symmetric potential is bounded above on `[0, K]`. -/
theorem bddAbove_image_spikeRSFreeEntropy (hlam : 0 ≤ lam) (K : ℝ) :
    BddAbove (spikeRSFreeEntropy μ lam '' Icc 0 K) :=
  (isCompact_Icc.image_of_continuousOn
    ((continuousOn_spikeRSFreeEntropy h2 hlam).mono Icc_subset_Ici_self)).bddAbove

/-- Derivative of `spikeRSFreeEntropy μ lam` on `(0, ∞)`:
`Φ_RS'(m) = (lam / 2) * (q(lam * m) - m)`. -/
theorem hasDerivAt_spikeRSFreeEntropy (hlam : 0 < lam) (hm : 0 < m) :
    HasDerivAt (spikeRSFreeEntropy μ lam)
      (lam / 2 * (scalarChannelOverlap μ (lam * m) - m)) m := by
  have h1 := (hasDerivAt_scalarChannelFreeEntropy h2 (mul_pos hlam hm)).comp m
    ((hasDerivAt_id m).const_mul lam)
  have h2 := ((hasDerivAt_pow 2 m).const_mul lam).div_const 4
  exact (h1.sub h2).congr_deriv (by ring)

/-- Derivative of `spikeRSFreeEntropy μ · m` in the signal-to-noise ratio, for `m ≥ 0`. -/
theorem hasDerivAt_spikeRSFreeEntropy_left (hlam : 0 < lam) (hm : 0 ≤ m) :
    HasDerivAt (fun l => spikeRSFreeEntropy μ l m)
      (m * scalarChannelOverlap μ (lam * m) / 2 - m ^ 2 / 4) lam := by
  simp only [spikeRSFreeEntropy_def]
  rcases hm.eq_or_lt with rfl | hm0
  · simpa using hasDerivAt_const lam (scalarChannelFreeEntropy μ 0)
  have h1 := (hasDerivAt_scalarChannelFreeEntropy h2 (mul_pos hlam hm0)).comp lam
    ((hasDerivAt_id' lam).mul_const m)
  exact (h1.sub (((hasDerivAt_id' lam).mul_const (m ^ 2)).div_const 4)).congr_deriv (by ring)

/-- The overlap `q(lam) = 𝔼 [⟨x⟩²]` lies in `[0, K]` if `𝔼 X² ≤ K`. -/
theorem scalarChannelOverlap_mem_Icc (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 ≤ lam) :
    scalarChannelOverlap μ lam ∈ Icc 0 K :=
  ⟨scalarChannelOverlap_nonneg μ lam, (scalarChannelOverlap_le h2 hlam).trans hK⟩

/-- **A step of state evolution increases the replica-symmetric potential**: for every `m ≥ 0`, the
potential at `q(lam m)` exceeds the one at `m` by at least `lam / 4 * (q(lam m) - m)²`. -/
theorem spikeRSFreeEntropy_add_sq_le (hlam : 0 ≤ lam) (hm : 0 ≤ m) :
    spikeRSFreeEntropy μ lam m + lam / 4 * (scalarChannelOverlap μ (lam * m) - m) ^ 2 ≤
      spikeRSFreeEntropy μ lam (scalarChannelOverlap μ (lam * m)) := by
  have h := scalarChannelFreeEntropy_add_mul_sub_le h2 (mul_nonneg hlam hm)
    (mul_nonneg hlam (scalarChannelOverlap_nonneg μ (lam * m)))
  simp only [spikeRSFreeEntropy_def]
  linear_combination h

/-- Every value of the replica-symmetric potential on `[0, ∞)` is at most its supremum over `[0, K]`
if `𝔼 X² ≤ K`. -/
theorem spikeRSFreeEntropy_le_sSup (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 ≤ lam) (hm : 0 ≤ m) :
    spikeRSFreeEntropy μ lam m ≤ sSup (spikeRSFreeEntropy μ lam '' Icc 0 K) := by
  exact (le_add_of_nonneg_right (by positivity)).trans
    ((spikeRSFreeEntropy_add_sq_le h2 hlam hm).trans
      (le_csSup (bddAbove_image_spikeRSFreeEntropy h2 hlam K) (mem_image_of_mem _
        (scalarChannelOverlap_mem_Icc h2 hK (mul_nonneg hlam hm)))))

/-- **The supremum of the replica-symmetric potential over all `m ≥ 0`** is the one over `[0, K]` if
`𝔼 X² ≤ K`. -/
theorem sSup_spikeRSFreeEntropy_Ici_eq (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 ≤ lam) :
    sSup (spikeRSFreeEntropy μ lam '' Ici 0) = sSup (spikeRSFreeEntropy μ lam '' Icc 0 K) := by
  have hK0 : 0 ≤ K := (integral_nonneg fun x => sq_nonneg x).trans hK
  have hb : ∀ y ∈ spikeRSFreeEntropy μ lam '' Ici 0,
      y ≤ sSup (spikeRSFreeEntropy μ lam '' Icc 0 K) := by
    rintro _ ⟨m, hm, rfl⟩
    exact spikeRSFreeEntropy_le_sSup h2 hK hlam hm
  exact le_antisymm (csSup_le (nonempty_Ici.image _) hb)
    (csSup_le_csSup ⟨_, hb⟩ ((nonempty_Icc.2 hK0).image _) (image_mono Icc_subset_Ici_self))

/-- The supremum of the replica-symmetric potential over `[0, K]` is attained. -/
theorem exists_isMaxOn_spikeRSFreeEntropy (hK0 : 0 ≤ K) (hlam : 0 ≤ lam) :
    ∃ m ∈ Icc 0 K, IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hK0)
    ((continuousOn_spikeRSFreeEntropy h2 hlam).mono Icc_subset_Ici_self)

/-- **Every maximizer is a fixed point of state evolution** (for `lam > 0`): let `m ≥ 0` maximize
`Φ_den(lam m) - lam m² / 4` over a set `S` which contains `q(lam m)`, for example `[0, ∞)`, or
`[0, K]` with `𝔼 X² ≤ K`. Then `q(lam m) = m`. -/
theorem scalarChannelOverlap_eq_self_of_isMaxOn {S : Set ℝ} (hlam : 0 < lam) (hm : 0 ≤ m)
    (hS : scalarChannelOverlap μ (lam * m) ∈ S) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) S m) :
    scalarChannelOverlap μ (lam * m) = m := by
  have h : lam / 4 * (scalarChannelOverlap μ (lam * m) - m) ^ 2 ≤ 0 := by
    linarith only [spikeRSFreeEntropy_add_sq_le h2 hlam.le hm, isMaxOn_iff.1 hmax _ hS]
  have h0 := nonpos_of_mul_nonpos_right h (by positivity)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h0.antisymm (sq_nonneg _)))

/-- **The maximizers over `[0, ∞)` are the maximizers over `[0, K]`** (for `lam > 0`) if
`𝔼 X² ≤ K`. -/
theorem isMaxOn_Ici_spikeRSFreeEntropy_iff (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 < lam) :
    m ∈ Ici 0 ∧ IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) m ↔
      m ∈ Icc 0 K ∧ IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m := by
  refine ⟨fun ⟨hm, h⟩ => ⟨?_, h.of_subset Icc_subset_Ici_self⟩, fun ⟨hm, h⟩ =>
    ⟨hm.1, fun t ht => (spikeRSFreeEntropy_le_sSup h2 hK hlam.le ht).trans
      (csSup_le ((nonempty_of_mem hm).image _) (forall_mem_image.2 h))⟩⟩
  rw [← scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm (scalarChannelOverlap_nonneg _ _) h]
  exact scalarChannelOverlap_mem_Icc h2 hK (mul_nonneg hlam.le hm)

/-- A maximizer `m` gives a supporting line with slope `m² / 4` of the replica-symmetric potential
as a function of the signal-to-noise ratio. -/
theorem spikeRSFreeEntropy_add_sq_mul_sub_le (hlam : 0 < lam) (hm : 0 ≤ m)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) m) {lam' : ℝ} (hlam' : 0 ≤ lam') :
    spikeRSFreeEntropy μ lam m + m ^ 2 / 4 * (lam' - lam) ≤ spikeRSFreeEntropy μ lam' m := by
  have h := scalarChannelFreeEntropy_add_mul_sub_le h2 (mul_nonneg hlam.le hm)
    (mul_nonneg hlam' hm)
  rw [scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm (scalarChannelOverlap_nonneg _ _) hmax]
    at h
  simp only [spikeRSFreeEntropy_def]
  linear_combination h

/-- **The maximizers are nondecreasing in the signal-to-noise ratio.** This holds for all maximizers
at two different signal-to-noise ratios, also where they are not unique. -/
theorem le_of_isMaxOn_spikeRSFreeEntropy_of_lt {lam' m' : ℝ} (hlam : 0 < lam) (h : lam < lam')
    (hm : 0 ≤ m) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Ici 0) m) (hm' : 0 ≤ m')
    (hmax' : IsMaxOn (spikeRSFreeEntropy μ lam') (Ici 0) m') : m ≤ m' := by
  have e := (spikeRSFreeEntropy_add_sq_mul_sub_le h2 hlam hm hmax (hlam.trans h).le).trans
    (hmax' hm)
  have e' := (spikeRSFreeEntropy_add_sq_mul_sub_le h2 (hlam.trans h) hm' hmax' hlam.le).trans
    (hmax hm')
  refine (sq_le_sq₀ hm hm').1 (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  linear_combination 4 * e + 4 * e'

/-- **The self-consistent equation (8.2) at every maximizer** (for `lam > 0`): in the situation of
`scalarChannelOverlap_eq_self_of_isMaxOn`, `m = 𝔼[X²] - MMSE(lam m)`. -/
theorem eq_second_moment_sub_mmse_of_isMaxOn {S : Set ℝ} (hlam : 0 < lam) (hm : 0 ≤ m)
    (hS : scalarChannelOverlap μ (lam * m) ∈ S) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) S m) :
    m = (∫ x, x ^ 2 ∂μ) - scalarChannelMMSE μ (lam * m) := by
  rw [scalarChannelMMSE_eq h2 (mul_nonneg hlam.le hm), sub_sub_cancel,
    scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm hS hmax]

/-- **A criterion for positive maximizers** (for `lam > 0`): if `q(lam m) > m` for all
`m ∈ (0, m₀)`, then the replica-symmetric potential is larger at `m₀` than at zero, and a maximizer
`m ≥ 0` over a set which contains `m₀` is positive. -/
theorem pos_of_isMaxOn_spikeRSFreeEntropy {S : Set ℝ} {m₀ : ℝ} (hlam : 0 < lam) (hm₀ : 0 < m₀)
    (h : ∀ m ∈ Ioo 0 m₀, m < scalarChannelOverlap μ (lam * m)) (hS : m₀ ∈ S) (hm : 0 ≤ m)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) S m) : 0 < m := by
  refine hm.lt_of_ne' fun h0 => ?_
  subst h0
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ _ hm₀
    ((continuousOn_spikeRSFreeEntropy h2 hlam.le).mono Icc_subset_Ici_self) fun t ht =>
      hasDerivAt_spikeRSFreeEntropy h2 hlam ht.1
  have h1 : 0 < lam / 2 * (scalarChannelOverlap μ (lam * c) - c) :=
    mul_pos (half_pos hlam) (sub_pos.2 (h c hc))
  rw [he, sub_zero] at h1
  exact (sub_pos.1 ((div_pos_iff_of_pos_right hm₀).1 h1)).not_ge (hmax hS)

/-- **Every maximizer is positive if `lam v² > 1`**, where `v` is the variance of the prior. The
prior has a finite second moment, which is at most `K`. -/
theorem pos_of_isMaxOn_spikeRSFreeEntropy_of_one_lt (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 < lam)
    (h : 1 < lam * Var[fun x => x; μ] ^ 2) (hm : m ∈ Icc 0 K)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m) : 0 < m := by
  have hv : 0 < Var[fun x => x; μ] := (variance_nonneg _ _).lt_of_ne' fun h0 => by
    rw [h0] at h
    norm_num at h
  have hvK : Var[fun x => x; μ] ≤ K := (variance_le_expectation_sq aestronglyMeasurable_id).trans hK
  have hlv := mul_pos hlam hv
  have hm₀ : 0 < Var[fun x => x; μ] - 1 / (lam * Var[fun x => x; μ]) := by
    rw [sub_pos, div_lt_iff₀ hlv]
    linarith only [h]
  refine pos_of_isMaxOn_spikeRSFreeEntropy (S := Icc 0 K) h2 hlam hm₀ (fun t ht =>
    lt_scalarChannelOverlap_of_lt h2 hlam.le ht.1 ?_) ⟨hm₀.le, (sub_le_self _ (by positivity)).trans
      hvK⟩ hm.1 hmax
  have h1 := mul_lt_mul_of_pos_left ht.2 hlv
  rw [mul_sub, mul_one_div_cancel hlv.ne'] at h1
  linarith only [h1]

/-! ### The supremum as a function of the signal-to-noise ratio -/

/-- At a maximizer `m` the derivative of the replica-symmetric free entropy in the signal-to-noise
ratio is `m² / 4`. -/
private theorem hasDerivAt_spikeRSFreeEntropy_of_isMaxOn (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 < lam)
    (hm : 0 ≤ m) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m) :
    HasDerivAt (fun l => spikeRSFreeEntropy μ l m) (m ^ 2 / 4) lam :=
  (hasDerivAt_spikeRSFreeEntropy_left h2 hlam hm).congr_deriv (by
    rw [scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm
      (scalarChannelOverlap_mem_Icc h2 hK (mul_nonneg hlam.le hm)) hmax]
    ring)

/-- **Derivative of the variational free entropy**: let `𝔼 X² ≤ K`. At a signal-to-noise ratio `lam`
where `Φ_den(lam m) - lam m² / 4` has a unique maximizer `m₀` on `[0, K]`, the supremum is
differentiable in `lam` with derivative `m₀² / 4`. -/
theorem hasDerivAt_sSup_spikeRSFreeEntropy (hK : ∫ x, x ^ 2 ∂μ ≤ K) {m₀ : ℝ} (hlam : 0 < lam)
    (hm₀ : m₀ ∈ Icc 0 K) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m₀)
    (huniq : ∀ m ∈ Icc 0 K, IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m → m = m₀) :
    HasDerivAt (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 K)) (m₀ ^ 2 / 4) lam := by
  have h := hasDerivAt_sSup_image (F := spikeRSFreeEntropy μ) (h₀ := lam) isCompact_Icc
    (F' := fun l t => t * scalarChannelOverlap μ (l * t) / 2 - t ^ 2 / 4)
    ((continuousOn_spikeRSFreeEntropy h2 hlam.le).mono
      Icc_subset_Ici_self).upperSemicontinuousOn (fun t ht => ?_) ?_ hm₀ hmax
    fun t ht htm => by rw [huniq t ht htm]
  · refine h.congr_deriv ?_
    rw [scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm₀.1
      (scalarChannelOverlap_mem_Icc h2 hK (mul_nonneg hlam.le hm₀.1)) hmax]
    ring
  · have hc : ContinuousOn (fun p : ℝ × ℝ => p.2 * scalarChannelOverlap μ (p.1 * p.2) / 2 -
        p.2 ^ 2 / 4) (Ici 0 ×ˢ Icc 0 K) := by
      have h3 := (continuousOn_scalarChannelOverlap h2).comp
        (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => p.1 * p.2) (Ici 0 ×ˢ Icc 0 K))
        fun p hp => mul_nonneg hp.1 hp.2.1
      exact ((continuousOn_snd.mul h3).div_const 2).sub (by fun_prop)
    exact (hc (lam, t) ⟨hlam.le, ht⟩).mono_of_mem_nhdsWithin <| by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod (Ici_mem_nhds hlam) self_mem_nhdsWithin
  · filter_upwards [Ioi_mem_nhds hlam] with l hl t ht
    exact hasDerivAt_spikeRSFreeEntropy_left h2 hl ht.1

/-- **The variational free entropy of the spiked Wigner model is differentiable exactly where the
maximizer is unique.** -/
theorem differentiableAt_sSup_spikeRSFreeEntropy_iff (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 < lam) :
    DifferentiableAt ℝ (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 K)) lam ↔
      ∃! m, m ∈ Icc 0 K ∧ IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m := by
  refine ⟨fun h => ?_, fun ⟨m, ⟨hm, hmax⟩, huniq⟩ =>
    (hasDerivAt_sSup_spikeRSFreeEntropy h2 hK hlam hm hmax fun t ht htm =>
      huniq t ⟨ht, htm⟩).differentiableAt⟩
  obtain ⟨m, hm, hmax⟩ := exists_isMaxOn_spikeRSFreeEntropy h2
    ((integral_nonneg fun x => sq_nonneg x).trans hK) hlam.le
  have hbdd : ∀ᶠ l in 𝓝 lam, BddAbove (spikeRSFreeEntropy μ l '' Icc 0 K) := by
    filter_upwards [Ioi_mem_nhds hlam] with l hl
    exact bddAbove_image_spikeRSFreeEntropy h2 (le_of_lt hl) K
  have hd {t : ℝ} (ht : t ∈ Icc 0 K) (htm : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) t) :=
    h.hasDerivAt.eq_of_isMaxOn_sSup_image hbdd ht htm
      (hasDerivAt_spikeRSFreeEntropy_of_isMaxOn h2 hK hlam ht.1 htm)
  refine ⟨m, ⟨hm, hmax⟩, fun t ⟨ht, htm⟩ => (sq_eq_sq₀ ht.1 hm.1).1 ?_⟩
  linarith only [hd ht htm, hd hm hmax]

/-- The variational free entropy of the spiked Wigner model is convex in the signal-to-noise
ratio. -/
theorem convexOn_sSup_spikeRSFreeEntropy (hK0 : 0 ≤ K) :
    ConvexOn ℝ (Ici 0) fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 K) := by
  have : Nonempty (Icc 0 K) := ⟨⟨0, le_rfl, hK0⟩⟩
  simp only [sSup_image']
  refine convexOn_ciSup (g := fun (m : Icc 0 K) l => spikeRSFreeEntropy μ l m)
    (fun m => ?_) fun l hl => ?_
  · have hlin : ConvexOn ℝ (Ici 0) fun l : ℝ => -(l * (m : ℝ) ^ 2 / 4) :=
      ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
    have hψ : ConvexOn ℝ (Ici 0) fun l : ℝ => scalarChannelFreeEntropy μ (l * m) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      have h := (convexOn_scalarChannelFreeEntropy h2).2
        (mul_nonneg hx m.property.1) (mul_nonneg hy m.property.1) ha hb hab
      simpa only [smul_eq_mul, add_mul, mul_assoc] using h
    refine (hψ.add hlin).congr fun l _ => ?_
    simp only [Pi.add_apply, spikeRSFreeEntropy_def, sub_eq_add_neg]
  · simpa only [image_eq_range] using bddAbove_image_spikeRSFreeEntropy h2 hl K

/-- **The variational free entropy of the spiked Wigner model is differentiable, and the maximizer
is unique, for all but countably many signal-to-noise ratios.** -/
theorem countable_not_differentiableAt_sSup_spikeRSFreeEntropy (hK0 : 0 ≤ K) :
    {lam ∈ Ioi (0 : ℝ) | ¬DifferentiableAt ℝ
      (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 K)) lam}.Countable := by
  simpa only [interior_Ici] using
    (convexOn_sSup_spikeRSFreeEntropy h2 hK0).countable_not_differentiableAt

end ProbabilityTheory
