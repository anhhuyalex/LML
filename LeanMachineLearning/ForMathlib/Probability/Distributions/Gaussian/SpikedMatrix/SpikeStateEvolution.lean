/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AmpDenoiser
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeReplicaPotential
import LeanMachineLearning.ForMathlib.Topology.Order.MonotoneIterate
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment


/-!
# State evolution of approximate message passing for the spike-Wigner model

This file formalizes the state evolution of Krzakala--Zdeborová, Section 9.3, Eqs. (9.44)--(9.45),
for a prior `μ` on `ℝ` with a finite second moment. Let `K ≥ 𝔼 X²`, for example `K = R²` for a prior
on `[-R, R]`. At the iteration `t` the AMP local field is distributed as
`lam m^t x₀ + √(lam m^t) z`, and the overlap evolves by `m^{t+1} = 𝔼 [x₀ η(lam m^t, h)]`. By the
Nishimori identity of the scalar channel, this is `m^{t+1} = q(lam m^t)`, where `q` is the overlap
of Chapter 7 (`integral_mul_denoiser_eq_overlap`).

The rigorous statement of the book (Theorem 16, due to Bolthausen and Bayati--Montanari) is that
the AMP iterates follow this recursion as `N → ∞`; it is not formalized here. What is proved is
the analysis of the recursion itself: the map `m ↦ q(lam m)` maps `[0, K]` into itself and is
nondecreasing and continuous, so the iterates from either side of a fixed point converge
monotonically to a fixed point, which solves the self-consistent equation `m = 𝔼[X²] - MMSE(lam m)`
of Chapter 8. From the informative start `m⁰ = K` the limit dominates every maximizer of the
replica-symmetric potential of Chapter 8.

## Main results

* `ProbabilityTheory.integral_mul_denoiser_eq_overlap`: Eq. (9.45), `𝔼 [x₀ η] = q`.
* `ProbabilityTheory.exists_tendsto_iterate_scalarChannelOverlap_of_le`: convergence from below
  to the least fixed point above the start.
* `ProbabilityTheory.exists_tendsto_iterate_scalarChannelOverlap_of_apply_le`: convergence from
  above to the greatest fixed point below the start.
* `ProbabilityTheory.exists_tendsto_iterate_scalarChannelOverlap_from_top`: the limit from `K`
  dominates every maximizer of `Φ_den(lam m) - lam m² / 4`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 9, Section 9.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Function

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ)
include h2

/-- **Eq. (9.45):** the state evolution `m ↦ 𝔼 [x₀ η(lam m, lam m x₀ + √(lam m) z)]` is the
overlap `q(lam m)` of the scalar Gaussian channel. -/
theorem integral_mul_denoiser_eq_overlap {s : ℝ} (hs : 0 ≤ s) :
    ∫ p : ℝ × ℝ, p.1 * η[μ, s, (s * p.1 + √s * p.2)] ∂μ.prod (gaussianReal 0 1) =
      scalarChannelOverlap μ s := by
  rw [← integral_mul_scalarChannelPosteriorMean_eq_overlap h2 hs]
  refine integral_congr_ae (.of_forall fun p => ?_)
  beta_reduce
  rw [show s * p.1 + √s * p.2 = √s * (√s * p.1 + p.2) by
    rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hs], denoiser_sqrt_mul_eq_postMean]

variable {lam K : ℝ}

/-- The state-evolution map `m ↦ q(lam m)` sends `[0, K]` into itself. -/
private theorem mapsTo_scalarChannelOverlap_mul (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 ≤ lam) :
    MapsTo (fun m => scalarChannelOverlap μ (lam * m)) (Icc 0 K) (Icc 0 K) :=
  fun _ hm => scalarChannelOverlap_mem_Icc h2 hK (mul_nonneg hlam hm.1)

/-- The state-evolution map is nondecreasing on `[0, ∞)`. -/
private theorem monotoneOn_scalarChannelOverlap_mul (hlam : 0 ≤ lam) :
    MonotoneOn (fun m => scalarChannelOverlap μ (lam * m)) (Ici 0) :=
  fun _ hm _ hn hmn => monotoneOn_scalarChannelOverlap_Ici h2
    (mem_Ici.2 (mul_nonneg hlam hm)) (mem_Ici.2 (mul_nonneg hlam hn))
    (mul_le_mul_of_nonneg_left hmn hlam)

/-- The state-evolution map is continuous on `[0, ∞)`. -/
private theorem continuousOn_scalarChannelOverlap_mul (hlam : 0 ≤ lam) :
    ContinuousOn (fun m => scalarChannelOverlap μ (lam * m)) (Ici 0) :=
  (continuousOn_scalarChannelOverlap h2).comp
    (continuous_const.mul continuous_id).continuousOn
    fun _ hm => mul_nonneg hlam hm

/-- **State evolution from below** (Section 9.3, Eq. (9.45)): started at `m₀ ∈ [0, K]` with
`m₀ ≤ q(lam m₀)`, the iterates `m^{t+1} = q(lam m^t)` increase to the least solution
`L = q(lam L)` of the self-consistent equation in `[m₀, K]`. -/
theorem exists_tendsto_iterate_scalarChannelOverlap_of_le (hK : ∫ x, x ^ 2 ∂μ ≤ K)
    (hlam : 0 ≤ lam) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Icc 0 K) (h : m₀ ≤ scalarChannelOverlap μ (lam * m₀)) :
    ∃ L ∈ Icc m₀ K, scalarChannelOverlap μ (lam * L) = L ∧
      (∀ p ∈ Icc m₀ K, scalarChannelOverlap μ (lam * p) = p → L ≤ p) ∧
      Tendsto (fun t : ℕ => (fun m => scalarChannelOverlap μ (lam * m))^[t] m₀) atTop (𝓝 L) :=
  MonotoneOn.exists_tendsto_iterate_of_le_apply
    ((monotoneOn_scalarChannelOverlap_mul h2 hlam).mono Icc_subset_Ici_self)
    ((continuousOn_scalarChannelOverlap_mul h2 hlam).mono Icc_subset_Ici_self)
    (mapsTo_scalarChannelOverlap_mul h2 hK hlam) hm₀ h

/-- **State evolution from above**: started at `m₀ ∈ [0, K]` with `q(lam m₀) ≤ m₀`, the
iterates decrease to the greatest solution `L = q(lam L)` of the self-consistent equation in
`[0, m₀]`. -/
theorem exists_tendsto_iterate_scalarChannelOverlap_of_apply_le (hK : ∫ x, x ^ 2 ∂μ ≤ K)
    (hlam : 0 ≤ lam) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Icc 0 K) (h : scalarChannelOverlap μ (lam * m₀) ≤ m₀) :
    ∃ L ∈ Icc 0 m₀, scalarChannelOverlap μ (lam * L) = L ∧
      (∀ p ∈ Icc 0 m₀, scalarChannelOverlap μ (lam * p) = p → p ≤ L) ∧
      Tendsto (fun t : ℕ => (fun m => scalarChannelOverlap μ (lam * m))^[t] m₀) atTop (𝓝 L) :=
  MonotoneOn.exists_tendsto_iterate_of_apply_le
    ((monotoneOn_scalarChannelOverlap_mul h2 hlam).mono Icc_subset_Ici_self)
    ((continuousOn_scalarChannelOverlap_mul h2 hlam).mono Icc_subset_Ici_self)
    (mapsTo_scalarChannelOverlap_mul h2 hK hlam) hm₀ h

/-- **State evolution converges to a fixed point from every start in `[0, K]`.** -/
theorem exists_tendsto_iterate_scalarChannelOverlap (hK : ∫ x, x ^ 2 ∂μ ≤ K) (hlam : 0 ≤ lam)
    {m₀ : ℝ} (hm₀ : m₀ ∈ Icc 0 K) :
    ∃ L ∈ Icc 0 K, scalarChannelOverlap μ (lam * L) = L ∧
      Tendsto (fun t : ℕ => (fun m => scalarChannelOverlap μ (lam * m))^[t] m₀) atTop (𝓝 L) := by
  rcases le_total m₀ (scalarChannelOverlap μ (lam * m₀)) with h | h
  · obtain ⟨L, hL, h1, -, h2⟩ := exists_tendsto_iterate_scalarChannelOverlap_of_le h2 hK hlam hm₀ h
    exact ⟨L, ⟨hm₀.1.trans hL.1, hL.2⟩, h1, h2⟩
  · obtain ⟨L, hL, h1, -, h2⟩ :=
      exists_tendsto_iterate_scalarChannelOverlap_of_apply_le h2 hK hlam hm₀ h
    exact ⟨L, ⟨hL.1, hL.2.trans hm₀.2⟩, h1, h2⟩

/-- **State evolution from the informative start `m⁰ = K` dominates every maximizer of the
replica-symmetric potential** (Sections 8.4 and 9.3): the iterates `m^{t+1} = q(lam m^t)` decrease
to the greatest fixed point `L` of the map in `[0, K]`, and `m ≤ L` for every maximizer `m` of
`Φ_den(lam m) - lam m² / 4` on `[0, K]`, since such an `m` is itself a fixed point. Hence, if
`L` is a maximizer, then it is the largest one. The theorem is about the scalar recursion: that the
AMP algorithm follows this recursion (Theorem 16 of the notes) is not proved here. -/
theorem exists_tendsto_iterate_scalarChannelOverlap_from_top (hK : ∫ x, x ^ 2 ∂μ ≤ K)
    (hlam : 0 < lam) {m : ℝ}
    (hm : m ∈ Icc 0 K)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 K) m) :
    ∃ L ∈ Icc 0 K, L = (∫ x, x ^ 2 ∂μ) - scalarChannelMMSE μ (lam * L) ∧ m ≤ L ∧
      Tendsto (fun t : ℕ => (fun m => scalarChannelOverlap μ (lam * m))^[t] K) atTop
        (𝓝 L) := by
  have hK0 : K ∈ Icc 0 K := ⟨(integral_nonneg fun x => sq_nonneg x).trans hK, le_rfl⟩
  have hmem {t : ℝ} (ht : 0 ≤ t) := scalarChannelOverlap_mem_Icc h2 hK (mul_nonneg hlam.le ht)
  obtain ⟨L, hL, hfix, hgreat, hlim⟩ := exists_tendsto_iterate_scalarChannelOverlap_of_apply_le h2
    hK hlam.le hK0 (hmem hK0.1).2
  have hmfix := scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm.1 (hmem hm.1) hmax
  refine ⟨L, hL, ?_, hgreat m hm hmfix, hlim⟩
  rw [scalarChannelMMSE_eq h2 (mul_nonneg hlam.le hL.1), sub_sub_cancel, hfix]

end ProbabilityTheory
