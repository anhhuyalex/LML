/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikeUpperBoundLimit
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The spike-Wigner free entropy limit, self-consistent equation, and phase transitions (L6)

This file combines the finite-`N` lower bound (`SpikeEndpoints.lean`) and the `limsup` upper bound
(`SpikeUpperBoundLimit.lean`) to prove the replica-symmetric formula for the spike-Wigner model
(Krzakala--Zdeborová, Section 8.4), derives the self-consistent equation (8.2) at every maximizer
(including the endpoints `m = 0` and `m = R²`), and proves the exact phase transition thresholds
at `λ = 1` for the Gaussian prior (Exercise 8.1 a--b) and the Rademacher prior (Exercise 8.2,
model 1).

Note that the Gaussian prior `N(0, 1)` is unbounded, so Exercise 8.1 is proved directly for the
scalar channel rather than through the bounded-prior matrix limit theorem. Numerical simulations
(Exercise 8.1 c) and the numerical first-order transition for the sparse Rademacher model
(Exercise 8.2, model 2) are not formalized.

## Main results

* `ProbabilityTheory.continuousOn_scalarChannelFreeEntropy_Ici`: continuity of `Φ_den` on
  `[0, ∞)`.
* `ProbabilityTheory.exists_isMaxOn_spikeRSFreeEntropy`: the supremum of
  `Φ_den(λ m) - λ m² / 4` on `[0, R²]` is attained.
* `ProbabilityTheory.tendsto_integral_log_spikeWignerZ`:
  `(1 / (N + 1)) 𝔼 log Z_B(Fin (N + 1)) → sup_{m ∈ [0, R²]} [Φ_den(λ m) - λ m² / 4]`.
* `ProbabilityTheory.eq_second_moment_sub_mmse_of_isMaxOn`: at every maximizer `m ∈ [0, R²]`
  (for `λ > 0`), `m = 𝔼[X²] - MMSE(λ m)`.
* `ProbabilityTheory.gaussianPrior_scalarChannelOverlap`,
  `ProbabilityTheory.exists_pos_gaussianPrior_selfConsistent_iff`: Exercise 8.1 (a--b).
* `ProbabilityTheory.exists_pos_rademacherPrior_selfConsistent_iff`: Exercise 8.2, model 1.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Sections 8.4--8.5.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Continuity of `Φ_den` and the spike-Wigner limit theorem -/

section Limit

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

/-- Continuity of `s ↦ scalarChannelMoment μ s (√s * p.1 + p.2) (· ^ k)` on `[0, u]` for a
bounded prior `μ`. -/
private theorem continuousOn_scalarChannelMoment_pow_comp (k : ℕ) (u : ℝ) (p : ℝ × ℝ) :
    ContinuousOn (fun s => Mom[k, μ, s, (√s * p.1 + p.2)]) (Icc 0 u) := by
  have hR : 0 ≤ R := by obtain ⟨x, hx⟩ := hμ.exists; exact (abs_nonneg x).trans hx
  intro s hs
  refine continuousWithinAt_of_dominated
    (bound := fun _x => R ^ k * exp (√u * R * (√u * |p.1| + |p.2|) + u * R ^ 2 / 2)) ?_ ?_
    (integrable_const _) ?_
  · exact .of_forall fun t => (by fun_prop :
      Continuous fun x => x ^ k * exp (√t * x * (√t * p.1 + p.2) - t * x ^ 2 / 2))
      |>.aestronglyMeasurable
  · refine eventually_of_mem self_mem_nhdsWithin fun t ht => ?_
    filter_upwards [hμ] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (exp_pos _).le]
    have htri : |√t * p.1 + p.2| ≤ √u * |p.1| + |p.2| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      gcongr; exact ht.2
    have hxp : |x| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
    have he : exp (√t * x * (√t * p.1 + p.2) - t * x ^ 2 / 2) ≤
        exp (√u * R * (√u * |p.1| + |p.2|) + u * R ^ 2 / 2) := by
      refine exp_le_exp.2 ((le_abs_self _).trans ((abs_scalarChannelEnergy_le ht.1 hx _).trans ?_))
      gcongr
      · exact ht.2
      · exact ht.2
    exact mul_le_mul hxp he (exp_pos _).le (pow_nonneg hR k)
  · exact .of_forall fun x => (by
      fun_prop :
      Continuous fun t => x ^ k * exp (√t * x * (√t * p.1 + p.2) - t * x ^ 2 / 2)
      ).continuousWithinAt

omit hμ in
/-- `[0, s₀ + 1]` is a neighbourhood of `s₀` within `[0, ∞)`. -/
private theorem Icc_mem_nhdsWithin_Ici_succ (s₀ : ℝ) : Icc 0 (s₀ + 1) ∈ 𝓝[Ici 0] s₀ :=
  mem_nhdsWithin.2 ⟨Iio (s₀ + 1), isOpen_Iio, by simp, fun _ ⟨h2, h1⟩ => ⟨h1, h2.le⟩⟩

/-- Continuity of `s ↦ scalarChannelFreeEntropy μ s` on `[0, ∞)` for a bounded prior `μ`. -/
theorem continuousOn_scalarChannelFreeEntropy_Ici :
    ContinuousOn (scalarChannelFreeEntropy μ) (Ici 0) := by
  have hR : 0 ≤ R := by obtain ⟨x, hx⟩ := hμ.exists; exact (abs_nonneg x).trans hx
  intro s₀ hs₀
  set u : ℝ := s₀ + 1
  have hu : 0 ≤ u := by linarith [mem_Ici.1 hs₀]
  obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_log_Z hμ hu
  have hbound (s : ℝ) (hs : s ∈ Icc 0 u) (p : ℝ × ℝ) :
      |log (Z[μ, s, (√s * p.1 + p.2)])| ≤
        C * exp (c * (√u * |p.1| + |p.2|)) := by
    refine (hb s hs (√s * p.1 + p.2)).trans ?_
    have htri : |√s * p.1 + p.2| ≤ √u * |p.1| + |p.2| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      gcongr; exact hs.2
    gcongr
  have hint_dom : Integrable (fun p : ℝ × ℝ => C * exp (c * (√u * |p.1| + |p.2|)))
      (μ.prod (gaussianReal 0 1)) := by
    have hg : Integrable (fun ω : ℝ => exp (c * |ω|)) (gaussianReal 0 1) :=
      integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) c
    have h1 := (hg.comp_snd μ).const_mul (C * exp (c * √u * R))
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : c * (√u * |p.1| + |p.2|) ≤ c * √u * R + c * |p.2| := by
      have hmul : √u * |p.1| ≤ √u * R := mul_le_mul_of_nonneg_left hp (sqrt_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hmul hc]
    calc C * exp (c * (√u * |p.1| + |p.2|))
        ≤ C * exp (c * √u * R + c * |p.2|) := by gcongr
      _ = C * exp (c * √u * R) * exp (c * |p.2|) := by rw [exp_add]; ring
  have hcont_pt (p : ℝ × ℝ) :
      ContinuousOn (fun s => log (Z[μ, s, (√s * p.1 + p.2)])) (Icc 0 u) := by
    have hZ : ContinuousOn (fun s => Z[μ, s, (√s * p.1 + p.2)]) (Icc 0 u) := by
      simpa [] using
        continuousOn_scalarChannelMoment_pow_comp hμ 0 u p
    exact fun s hs => (hZ s hs).log (scalarChannelZ_pos hμ hs.1 _).ne'
  have hcont_Icc : ContinuousOn (fun s =>
      ∫ p : ℝ × ℝ, log (Z[μ, s, (√s * p.1 + p.2)])
        ∂μ.prod (gaussianReal 0 1))
      (Icc 0 u) :=
    continuousOn_of_dominated (s := Icc 0 u)
      (fun s hs => ((continuous_log_scalarChannelZ hμ hs.1).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => √s * p.1 + p.2)).aestronglyMeasurable)
      (fun s hs => .of_forall fun p => by
        simpa [Real.norm_eq_abs] using hbound s hs p)
      hint_dom
      (.of_forall fun p => hcont_pt p)
  have hmem : Icc 0 u ∈ 𝓝[Ici 0] s₀ := Icc_mem_nhdsWithin_Ici_succ s₀
  exact (hcont_Icc s₀ ⟨hs₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Continuity of `s ↦ scalarChannelOverlap μ s` on `[0, ∞)` for a bounded prior `μ`. -/
theorem continuousOn_scalarChannelOverlap_Ici :
    ContinuousOn (scalarChannelOverlap μ) (Ici 0) := by
  have hR : 0 ≤ R := by obtain ⟨x, hx⟩ := hμ.exists; exact (abs_nonneg x).trans hx
  intro s₀ hs₀
  set u : ℝ := s₀ + 1
  have hu : 0 ≤ u := by linarith [mem_Ici.1 hs₀]
  have hcont_pt (p : ℝ × ℝ) :
      ContinuousOn (fun s => postMean[μ, s, (√s * p.1 + p.2)] ^ 2) (Icc 0 u) := by
    have h1 := continuousOn_scalarChannelMoment_pow_comp hμ 1 u p
    have h0 : ContinuousOn (fun s => Z[μ, s, (√s * p.1 + p.2)]) (Icc 0 u) := by
      simpa [] using
        continuousOn_scalarChannelMoment_pow_comp hμ 0 u p
    have hmean : ContinuousOn (fun s => postMean[μ, s, (√s * p.1 + p.2)])
        (Icc 0 u) :=
      (h1.div h0 fun s hs => (scalarChannelZ_pos hμ hs.1 _).ne').congr fun s _ =>
        scalarChannelPosteriorMean_eq (√s * p.1 + p.2)
    exact hmean.pow 2
  have hcont_Icc : ContinuousOn (scalarChannelOverlap μ) (Icc 0 u) := by
    rw [show scalarChannelOverlap μ = fun s =>
        ∫ p : ℝ × ℝ, postMean[μ, s, (√s * p.1 + p.2)] ^ 2
          ∂μ.prod (gaussianReal 0 1) from rfl]
    exact continuousOn_of_dominated (s := Icc 0 u)
      (fun s hs => (((continuous_scalarChannelPosteriorMean hμ hs.1).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => √s * p.1 + p.2)).pow 2
        ).aestronglyMeasurable)
      (fun s hs => .of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hbd := abs_scalarChannelPosteriorMean_le hμ hs.1 (√s * p.1 + p.2)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2)
      (integrable_const (R ^ 2))
      (.of_forall hcont_pt)
  have hmem : Icc 0 u ∈ 𝓝[Ici 0] s₀ := Icc_mem_nhdsWithin_Ici_succ s₀
  exact (hcont_Icc s₀ ⟨hs₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Continuity of `m ↦ spikeRSFreeEntropy μ lam m` on `[0, R²]`. -/
theorem continuousOn_spikeRSFreeEntropy {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) := by
  have h1 : ContinuousOn (fun m => scalarChannelFreeEntropy μ (lam * m)) (Icc 0 (R ^ 2)) :=
    (continuousOn_scalarChannelFreeEntropy_Ici hμ).comp (by fun_prop)
      fun m hm => mul_nonneg hlam hm.1
  exact h1.sub (by fun_prop)

/-- The supremum of `spikeRSFreeEntropy μ lam` on `[0, R²]` is attained. -/
theorem exists_isMaxOn_spikeRSFreeEntropy {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ m ∈ Icc 0 (R ^ 2), IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) m :=
  isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, sq_nonneg R⟩
    (continuousOn_spikeRSFreeEntropy hμ hlam)

/-- **Limit theorem for the spike-Wigner free entropy (Krzakala--Zdeborová, Section 8.4).**
For any probability prior `μ` supported in `[-R, R]` and any `lam ≥ 0`,
`(1 / (N + 1)) 𝔼 log Z_B(Fin (N + 1)) → sup_{m ∈ [0, R²]} [Φ_den(λ m) - λ m² / 4]`. -/
theorem tendsto_integral_log_spikeWignerZ {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun N : ℕ =>
      (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (sSup (spikeRSFreeEntropy μ lam '' Icc 0 (R ^ 2)))) := by
  obtain ⟨m₀, hm₀, hmax⟩ := exists_isMaxOn_spikeRSFreeEntropy hμ hlam
  set S : ℝ := spikeRSFreeEntropy μ lam m₀
  have hS_eq : sSup (spikeRSFreeEntropy μ lam '' Icc 0 (R ^ 2)) = S :=
    IsGreatest.csSup_eq ⟨⟨m₀, hm₀, rfl⟩, fun _ ⟨m, hm, he⟩ => he ▸ hmax hm⟩
  rw [hS_eq]
  set f : ℕ → ℝ := fun N =>
    (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
      ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
      ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ)
  have hlow (N : ℕ) : S ≤ f N := by
    have h := scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ (ι := Fin (N + 1))
      μ hμ hlam hm₀.1
    simpa [f, S, spikeRSFreeEntropy_def, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h
  have hup : limsup f atTop ≤ S :=
    limsup_integral_log_spikeWignerZ_le μ hμ hlam fun m hm => hmax hm
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨K, _, hbd⟩ := exists_card_integral_log_spikeWignerZ_le μ hμ hlam one_pos
      (fun m hm => hmax hm)
    refine isBoundedUnder_of_eventually_le (a := S + lam / 2 + lam * R ^ 4 / 2 +
        2 * Real.log K + (2 * lam * (R * R + R) ^ 2 +
          (3 * lam * R ^ 2 * R ^ 2 / 2 + √(lam * R ^ 2) * R) ^ 2 / 2))
      (Eventually.of_forall fun N => ?_)
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hN := hbd (ι := Fin (N + 1)) (t := 1) one_pos le_rfl
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast ‹_›)
    simp only [Fintype.card_fin, mul_one, one_pow] at hN
    have h2 : lam * R ^ 4 / (2 * ((N + 1 : ℕ) : ℝ)) ≤ lam * R ^ 4 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : 2 * Real.log K / ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log K :=
      div_le_self (by positivity) h1
    change f N ≤ _ at hN
    linarith
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall hlow)) hup
    hbdd (isBoundedUnder_of_eventually_ge (Eventually.of_forall hlow))

/-! ### Self-consistent equation (8.2) at every maximizer -/

/-- Derivative of `spikeRSFreeEntropy μ lam` on `(0, ∞)`:
`Φ_RS'(m) = (lam / 2) * (q(lam * m) - m)`. -/
theorem hasDerivAt_spikeRSFreeEntropy {lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m) :
    HasDerivAt (spikeRSFreeEntropy μ lam)
      (lam / 2 * (scalarChannelOverlap μ (lam * m) - m)) m := by
  have h1 := (hasDerivAt_scalarChannelFreeEntropy hμ (mul_pos hlam hm)).comp m
    ((hasDerivAt_id m).const_mul lam)
  have h2 := ((hasDerivAt_pow 2 m).const_mul lam).div_const 4
  exact (h1.sub h2).congr_deriv (by ring)

/-- **The overlap is nondecreasing in the SNR** (`q' = 𝔼 [Var(x | Y)²] ≥ 0`). -/
theorem monotoneOn_scalarChannelOverlap_Ici : MonotoneOn (scalarChannelOverlap μ) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuousOn_scalarChannelOverlap_Ici hμ) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_scalarChannelOverlap hμ hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_scalarChannelOverlap hμ hx).deriv]
    exact integral_overlap_deriv_nonneg hμ hx.le

/-- **The overlap `q(lam) = 𝔼 [⟨x⟩²]` lies in `[0, R²]`.** -/
theorem scalarChannelOverlap_mem_Icc {lam : ℝ} (hlam : 0 ≤ lam) :
    scalarChannelOverlap μ lam ∈ Icc 0 (R ^ 2) := by
  rw [scalarChannelOverlap_def]
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (R ^ 2))
    (.of_forall fun p => ?_)).trans_eq (by simp)
  have hbd := abs_scalarChannelPosteriorMean_le hμ hlam (√lam * p.1 + p.2)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2

/-- At a maximizer `0` of `Φ_RS` on `[0, R²]` the overlap at zero SNR vanishes. -/
private theorem scalarChannelOverlap_zero_le_of_isMaxOn_zero {lam : ℝ} (hlam : 0 < lam)
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) 0) :
    scalarChannelOverlap μ 0 ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hRpos : 0 < R ^ 2 := by
    by_contra hle; push Not at hle
    have hR0 : R = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hle (sq_nonneg R))
    have hq0 : scalarChannelOverlap μ 0 = 0 := by
      rw [scalarChannelOverlap_def]
      refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
      have := abs_scalarChannelPosteriorMean_le hμ le_rfl (√0 * p.1 + p.2)
      have h0 := abs_nonpos_iff.1 (hR0 ▸ this)
      simp only [Real.sqrt_zero, zero_mul, zero_add] at h0 ⊢
      simpa using h0
    linarith
  -- Monotonicity of q gives Φ_den(lam*t) - Φ_den(0) ≥ (lam*t) * q(0) / 2 by MVT.
  have hq_mono := monotoneOn_scalarChannelOverlap_Ici hμ
  set t : ℝ := min (R ^ 2) (scalarChannelOverlap μ 0)
  have ht_pos : 0 < t := lt_min hRpos hpos
  have ht_mem : t ∈ Icc 0 (R ^ 2) := ⟨ht_pos.le, min_le_left _ _⟩
  have hlt_cont : ContinuousOn (scalarChannelFreeEntropy μ) (Icc 0 (lam * t)) :=
    (continuousOn_scalarChannelFreeEntropy_Ici hμ).mono Icc_subset_Ici_self
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (scalarChannelFreeEntropy μ)
    (fun s => scalarChannelOverlap μ s / 2) (mul_pos hlam ht_pos) hlt_cont
    (fun s hs => hasDerivAt_scalarChannelFreeEntropy hμ hs.1)
  rw [sub_zero, eq_div_iff (mul_pos hlam ht_pos).ne'] at hmv
  have hqc : scalarChannelOverlap μ 0 ≤ scalarChannelOverlap μ c :=
    hq_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hc.1.le) hc.1.le
  have hgt : spikeRSFreeEntropy μ lam 0 < spikeRSFreeEntropy μ lam t := by
    simp only [spikeRSFreeEntropy_def, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
    have h1 : lam * t * scalarChannelOverlap μ 0 / 2 ≤
        scalarChannelFreeEntropy μ (lam * t) - scalarChannelFreeEntropy μ 0 := by
      linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqc zero_le_two)
        (mul_pos hlam ht_pos).le]
    have h2 : lam * t ^ 2 / 4 < lam * t * scalarChannelOverlap μ 0 / 2 := by
      have h3 := mul_le_mul_of_nonneg_left (min_le_right (R ^ 2) (scalarChannelOverlap μ 0))
        (mul_pos hlam ht_pos).le
      have h4 : 0 < lam * t * t := mul_pos (mul_pos hlam ht_pos) ht_pos
      have h5 : lam * t ^ 2 = lam * t * t := by ring
      linarith
    linarith
  have hle0 : spikeRSFreeEntropy μ lam t ≤ spikeRSFreeEntropy μ lam 0 := hmax ht_mem
  linarith

/-- At a maximizer `R²` of `Φ_RS` on `[0, R²]` the overlap is at least `R²`. -/
private theorem le_scalarChannelOverlap_of_isMaxOn_right {lam : ℝ} (hlam : 0 < lam)
    (hmpos : 0 < R ^ 2) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) (R ^ 2)) :
    R ^ 2 ≤ scalarChannelOverlap μ (lam * R ^ 2) := by
  by_contra hlt; push Not at hlt
  have hd := hasDerivAt_spikeRSFreeEntropy hμ hlam hmpos
  have hneg : lam / 2 * (scalarChannelOverlap μ (lam * R ^ 2) - R ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hlt)
  have hslope := hd.tendsto_slope_zero_left
  have hslope' : Tendsto (fun t : ℝ => t⁻¹ * (spikeRSFreeEntropy μ lam (R ^ 2 + t) -
      spikeRSFreeEntropy μ lam (R ^ 2))) (𝓝[<] (0 : ℝ))
      (𝓝 (lam / 2 * (scalarChannelOverlap μ (lam * R ^ 2) - R ^ 2))) := by
    simpa using hslope
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (spikeRSFreeEntropy μ lam (R ^ 2 + t) -
      spikeRSFreeEntropy μ lam (R ^ 2)) < 0 := hslope'.eventually (Iio_mem_nhds hneg)
  obtain ⟨t, ht_prod, ht_gt, ht_neg⟩ :=
    (hev.and (Ioo_mem_nhdsLT (neg_lt_zero.2 hmpos))).exists
  have hmem : R ^ 2 + t ∈ Icc 0 (R ^ 2) := ⟨by linarith, by linarith⟩
  have hmax_t := hmax hmem
  have : 0 ≤ t⁻¹ * (spikeRSFreeEntropy μ lam (R ^ 2 + t) -
      spikeRSFreeEntropy μ lam (R ^ 2)) :=
    mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht_neg.le) (sub_nonpos.2 hmax_t)
  linarith

/-- **Self-consistent equation (8.2) at every maximizer `m ∈ [0, R²]` (for `lam > 0`).**
At any maximizer `m` of `Φ_den(lam * m) - lam * m² / 4` on `[0, R²]`,
`m = 𝔼[X²] - MMSE(lam * m)`. -/
theorem eq_second_moment_sub_mmse_of_isMaxOn {lam m : ℝ} (hlam : 0 < lam)
    (hm : m ∈ Icc 0 (R ^ 2))
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) m) :
    m = (∫ x, x ^ 2 ∂μ) - scalarChannelMMSE μ (lam * m) := by
  rw [scalarChannelMMSE_eq hμ (mul_nonneg hlam.le hm.1)]
  suffices h : scalarChannelOverlap μ (lam * m) = m by linarith
  by_cases hm0 : m = 0
  · subst hm0
    have hq_nn : 0 ≤ scalarChannelOverlap μ 0 := by
      rw [scalarChannelOverlap_def]; exact integral_nonneg fun _ => sq_nonneg _
    have hq_le := scalarChannelOverlap_zero_le_of_isMaxOn_zero hμ hlam hmax
    rw [mul_zero]; linarith
  · have hmpos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm0)
    by_cases hmR : m = R ^ 2
    · subst hmR
      have hle := (scalarChannelOverlap_mem_Icc hμ (mul_nonneg hlam.le (sq_nonneg R))).2
      have hge := le_scalarChannelOverlap_of_isMaxOn_right hμ hlam hmpos hmax
      linarith
    · have hmlt : m < R ^ 2 := lt_of_le_of_ne hm.2 hmR
      have hloc : IsLocalMax (spikeRSFreeEntropy μ lam) m :=
        hmax.isLocalMax (Icc_mem_nhds hmpos hmlt)
      have hz := hloc.hasDerivAt_eq_zero (hasDerivAt_spikeRSFreeEntropy hμ hlam hmpos)
      have hlp : lam / 2 ≠ 0 := by positivity
      linarith [(mul_eq_zero.1 hz).resolve_left hlp]

end Limit

/-! ### Exercise 8.1 (a--b): exact Gaussian scalar-channel overlap and BBP threshold -/

section GaussianBBP

/-- For the standard Gaussian prior `N(0, 1)` at SNR `s ≥ 0`, the scalar channel posterior mean is
`√s * y / (1 + s)`. -/
theorem gaussianPrior_scalarChannelPosteriorMean {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    postMean[(gaussianReal 0 1), s, y] = √s * y / (1 + s) := by
  have hv : 0 < 1 + s := by linarith
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x * exp (√s * x * y - s * x ^ 2 / 2) =
      (√(1 + s))⁻¹ * exp (s * y ^ 2 / (2 * (1 + s))) *
        gaussianPDFReal (√s * y / (1 + s)) (Real.toNNReal (1 + s)⁻¹) x := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one,
      Real.coe_toNNReal _ (inv_nonneg.2 hv.le)]
    have hsq : (√(2 * π))⁻¹ = (√(1 + s))⁻¹ * (√(2 * π * (1 + s)⁻¹))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv,
        ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    calc (√(2 * π))⁻¹ * exp (-(x - 0) ^ 2 / 2) * exp (√s * x * y - s * x ^ 2 / 2)
        = (√(1 + s))⁻¹ * (√(2 * π * (1 + s)⁻¹))⁻¹ *
            exp (-(x - 0) ^ 2 / 2 + (√s * x * y - s * x ^ 2 / 2)) := by
          rw [hsq, exp_add]; ring
      _ = (√(1 + s))⁻¹ * exp (s * y ^ 2 / (2 * (1 + s))) *
            ((√(2 * π * (1 + s)⁻¹))⁻¹ *
              exp (-(x - √s * y / (1 + s)) ^ 2 / (2 * (1 + s)⁻¹))) := by
          have hE : -(x - 0) ^ 2 / 2 + (√s * x * y - s * x ^ 2 / 2) =
              s * y ^ 2 / (2 * (1 + s)) + -(x - √s * y / (1 + s)) ^ 2 / (2 * (1 + s)⁻¹) := by
            field_simp
            linear_combination y ^ 2 * sq_sqrt hs
          rw [hE, exp_add]; ring
  have hv0 : Real.toNNReal (1 + s)⁻¹ ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, inv_nonpos, not_le]; positivity
  set c : ℝ := (√(1 + s))⁻¹ * exp (s * y ^ 2 / (2 * (1 + s)))
  set γ' : Measure ℝ := gaussianReal (√s * y / (1 + s)) (Real.toNNReal (1 + s)⁻¹)
  have hmoment (f : ℝ → ℝ) :
      ∫ x, f x * exp (√s * x * y - s * x ^ 2 / 2) ∂gaussianReal 0 1 = c * ∫ x, f x ∂γ' := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul hv0, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    calc gaussianPDFReal 0 1 x * (f x * exp (√s * x * y - s * x ^ 2 / 2))
        = f x * (gaussianPDFReal 0 1 x * exp (√s * x * y - s * x ^ 2 / 2)) := by ring
      _ = f x * (c * gaussianPDFReal (√s * y / (1 + s)) (Real.toNNReal (1 + s)⁻¹) x) := by
          rw [hpdf x]
      _ = _ := by ring
  have hZ : Z[(gaussianReal 0 1), s, y] = c := by
    simpa [] using hmoment fun _ => 1
  have hc : c ≠ 0 := by positivity
  rw [scalarChannelPosteriorMean_eq, hmoment, hZ,
    mul_div_cancel_left₀ _ hc]
  simp [γ', integral_id_gaussianReal]

/-- **Exercise 8.1 (a), Gaussian overlap:** for `X ∼ N(0, 1)` at SNR `s ≥ 0`,
`q(s) = s / (1 + s)`. -/
theorem gaussianPrior_scalarChannelOverlap {s : ℝ} (hs : 0 ≤ s) :
    scalarChannelOverlap (gaussianReal 0 1) s = s / (1 + s) := by
  have hv : 0 < 1 + s := by linarith
  rw [scalarChannelOverlap_def]
  simp_rw [gaussianPrior_scalarChannelPosteriorMean hs]
  have hsq : ∀ p : ℝ × ℝ, (√s * (√s * p.1 + p.2) / (1 + s)) ^ 2 =
      s / (1 + s) ^ 2 * (s * p.1 ^ 2 + 2 * √s * (p.1 * p.2) + p.2 ^ 2) := fun p => by
    rw [div_pow, mul_pow, sq_sqrt hs]
    linear_combination (s / (1 + s) ^ 2 * p.1 ^ 2) * sq_sqrt hs
  simp_rw [hsq, integral_const_mul]
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal 2).integrable_sq).comp_fst _
  have h2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal 2).integrable_sq).comp_snd _
  have h3 : Integrable (fun p : ℝ × ℝ => p.1 * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal 2).integrable (by norm_num)).mul_prod
      ((memLp_id_gaussianReal 2).integrable (by norm_num))
  have i1 : Integrable (fun p : ℝ × ℝ => s * p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := h1.const_mul s
  have i3 : Integrable (fun p : ℝ × ℝ => 2 * √s * (p.1 * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := h3.const_mul _
  have i13 : Integrable (fun p : ℝ × ℝ => s * p.1 ^ 2 + 2 * √s * (p.1 * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := i1.add i3
  rw [integral_add i13 h2, integral_add i1 i3, integral_const_mul, integral_const_mul]
  have hm1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    rw [integral_fun_fst (fun x : ℝ => x ^ 2), probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one]
  have hm2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    rw [integral_fun_snd (fun x : ℝ => x ^ 2), probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one]
  have hm3 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_id_gaussianReal, mul_zero]
  rw [hm1, hm2, hm3]; field_simp; ring

/-- **Exercise 8.1 (b), Gaussian self-consistent equation:** for `lam ≥ 0` and `m ≥ 0`,
`m = lam * m / (1 + lam * m)` iff `m = 0` or (`lam > 1` and `m = 1 - 1 / lam`). -/
theorem gaussianPrior_selfConsistent_iff {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m) :
    m = lam * m / (1 + lam * m) ↔ m = 0 ∨ (1 < lam ∧ m = 1 - 1 / lam) := by
  have hd : 0 < 1 + lam * m := by positivity
  constructor
  · intro h
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right
      have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have heq : 1 + lam * m = lam := by
        have h1 : m * (1 + lam * m) = lam * m := by rwa [eq_div_iff hd.ne'] at h
        have h2 : m * (1 + lam * m) = m * lam := by linarith
        exact mul_left_cancel₀ hm0 h2
      have hlam1 : 1 < lam := by
        have hl0 : lam ≠ 0 := by rintro rfl; simp at heq
        have := mul_pos (lt_of_le_of_ne hlam (Ne.symm hl0)) hmpos
        linarith
      refine ⟨hlam1, ?_⟩
      field_simp; linarith
  · rintro (rfl | ⟨hlam1, rfl⟩)
    · simp
    · field_simp; ring

/-- **Exercise 8.1 (b), BBP threshold:** the Gaussian self-consistent equation has a positive
solution iff `lam > 1`. -/
theorem exists_pos_gaussianPrior_selfConsistent_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∃ m > 0, m = scalarChannelOverlap (gaussianReal 0 1) (lam * m)) ↔ 1 < lam := by
  constructor
  · rintro ⟨m, hm, heq⟩
    rw [gaussianPrior_scalarChannelOverlap (mul_nonneg hlam hm.le),
      gaussianPrior_selfConsistent_iff hlam hm.le] at heq
    rcases heq with rfl | ⟨h1, _⟩
    · exact (lt_irrefl 0 hm).elim
    · exact h1
  · intro h1
    have hlam0 : 0 < lam := by linarith
    refine ⟨1 - 1 / lam, by change 0 < 1 - 1 / lam; rw [sub_pos, div_lt_one hlam0]; exact h1, ?_⟩
    rw [gaussianPrior_scalarChannelOverlap (mul_nonneg hlam (by
      rw [sub_nonneg, div_le_one hlam0]; linarith)),
      gaussianPrior_selfConsistent_iff hlam (by rw [sub_nonneg, div_le_one hlam0]; linarith)]
    exact Or.inr ⟨h1, rfl⟩

end GaussianBBP

/-! ### Exercise 8.2, model 1: exact Rademacher threshold at `lam = 1` -/

section RademacherTransition

/-- The Rademacher law on `ℝ` (`±1` with probability `1 / 2`). -/
local notation "ℛ" => rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)

instance : IsProbabilityMeasure ℛ :=
  ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The Rademacher prior is supported in `[-1, 1]`. -/
theorem ae_abs_le_one_rademacher : ∀ᵐ x ∂ℛ, |x| ≤ 1 := by
  rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  refine .of_forall fun u => ?_
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- `tanh² x < 1`. -/
private theorem tanh_sq_lt_one (x : ℝ) : tanh x ^ 2 < 1 :=
  sq_lt_one_iff_abs_lt_one _ |>.2 (abs_tanh_lt_one x)

/-- `0 < 1 - tanh² x`. -/
private theorem one_sub_tanh_sq_pos (x : ℝ) : 0 < 1 - tanh x ^ 2 := sub_pos.2 (tanh_sq_lt_one x)

/-- `1 - tanh² x ≤ 1`. -/
private theorem one_sub_tanh_sq_le_one (x : ℝ) : 1 - tanh x ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)

/-- Explicit posterior mean for `ℛ`: `⟨x⟩ = tanh (√s * y)`. -/
theorem scalarChannelPosteriorMean_rademacher (s y : ℝ) :
    postMean[ℛ, s, y] = tanh (√s * y) := by
  have e1 : exp (√s * 1 * y - s * 1 ^ 2 / 2) = exp (-(s / 2)) * exp (√s * y) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (√s * (-1) * y - s * (-1) ^ 2 / 2) = exp (-(s / 2)) * exp (-(√s * y)) := by
    rw [← exp_add]; congr 1; ring
  have hZ : Z[ℛ, s, y] = exp (-(s / 2)) * cosh (√s * y) := by
    rw [integral_map_rademacher (by fun_prop)]
    simp only [e1, e2, cosh_eq]; ring
  have hM : Mom[1, ℛ, s, y] = exp (-(s / 2)) * sinh (√s * y) := by
    rw [integral_map_rademacher (by fun_prop)]
    simp only [e1, e2, sinh_eq]; norm_num; ring
  rw [scalarChannelPosteriorMean_eq y, hM, hZ, tanh_eq_sinh_div_cosh]
  field_simp

/-- For `ℛ`, `q(0) = 0`. -/
theorem scalarChannelOverlap_rademacher_zero : scalarChannelOverlap ℛ 0 = 0 := by
  simp [scalarChannelOverlap_def]
  rw [integral_map_rademacher (g := fun x => x) continuous_id]
  norm_num

/-- Explicit posterior variance for `ℛ`: `Var(x | y) = 1 - tanh (√s * y)²`. -/
theorem scalarChannelPosteriorVar_rademacher {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    scalarChannelPosteriorVar ℛ s y = 1 - tanh (√s * y) ^ 2 := by
  have hZ_ne := (scalarChannelZ_pos (R := 1) ae_abs_le_one_rademacher hs y).ne'
  have h2 : Mom[2, ℛ, s, y] = Z[ℛ, s, y] := by
    rw [integral_map_rademacher (by fun_prop),
      integral_map_rademacher (by fun_prop)]
    norm_num
  rw [scalarChannelPosteriorVar_eq (R := 1) ae_abs_le_one_rademacher hs y, h2, div_self hZ_ne,
    ← scalarChannelPosteriorMean_eq y, scalarChannelPosteriorMean_rademacher]

/-- Explicit overlap for `ℛ`: `q(s) = 𝔼_{x₀, ω} [tanh (√s (√s x₀ + ω))²]`. -/
theorem scalarChannelOverlap_rademacher_eq {s : ℝ} :
    scalarChannelOverlap ℛ s =
      ∫ p : ℝ × ℝ, tanh (√s * (√s * p.1 + p.2)) ^ 2
        ∂(ℛ).prod (gaussianReal 0 1) := by
  rw [scalarChannelOverlap_def]
  simp_rw [scalarChannelPosteriorMean_rademacher]

/-- Continuity of `s ↦ scalarChannelOverlap ℛ s` on `[0, ∞)`. -/
theorem continuousOn_scalarChannelOverlap_rademacher :
    ContinuousOn (scalarChannelOverlap ℛ) (Ici 0) := by
  have heq : EqOn (scalarChannelOverlap ℛ)
      (fun s => ∫ p : ℝ × ℝ, tanh (√s * (√s * p.1 + p.2)) ^ 2
        ∂(ℛ).prod (gaussianReal 0 1)) (Ici 0) :=
    fun s _ => scalarChannelOverlap_rademacher_eq
  refine (continuousOn_of_dominated (s := Ici 0)
    (fun s _ => (by fun_prop : Continuous fun p : ℝ × ℝ =>
      tanh (√s * (√s * p.1 + p.2)) ^ 2).aestronglyMeasurable)
    (fun s _ => .of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (tanh_sq_lt_one _).le)
    (integrable_const (1 : ℝ))
    (.of_forall fun p => (by fun_prop : Continuous fun s =>
      tanh (√s * (√s * p.1 + p.2)) ^ 2).continuousOn)).congr heq

/-- Under `ℛ ⊗ N(0, 1)` the shifted noise `√c x + ω` is almost surely nonzero. -/
private theorem rademacher_prod_ne_zero_pos {c : ℝ} :
    0 < ((ℛ).prod (gaussianReal 0 1)) {p : ℝ × ℝ | √c * p.1 + p.2 ≠ 0} := by
  have hcompl : ((ℛ).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | √c * p.1 + p.2 = 0} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
    have hz (x : ℝ) : gaussianReal 0 1 {ω | √c * x + ω = 0} = 0 := by
      have : {ω : ℝ | √c * x + ω = 0} = {-(√c * x)} := by
        ext ω; simp [eq_neg_iff_add_eq_zero, add_comm]
      rw [this, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton _)]
      simp
    simp [hz]
  have : ((ℛ).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | √c * p.1 + p.2 ≠ 0} = 1 := by
    have he := measure_compl (s := {p : ℝ × ℝ | √c * p.1 + p.2 = 0})
      (measurableSet_eq_fun (g := fun _ => (0 : ℝ))
        (by fun_prop : Measurable fun p : ℝ × ℝ => √c * p.1 + p.2) measurable_const)
      (measure_ne_top ((ℛ).prod (gaussianReal 0 1)) _)
    simpa [Set.compl_def, hcompl] using he
  rw [this]; exact zero_lt_one

/-- For `c > 0` the squared Rademacher posterior variance has mean strictly below one. -/
private theorem integral_one_sub_tanh_sq_sq_lt_one {c : ℝ} (hc : 0 < c) :
    ∫ p : ℝ × ℝ, (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2
      ∂(ℛ).prod (gaussianReal 0 1) < 1 := by
  have hdiff_nn (p : ℝ × ℝ) :
      0 ≤ 1 - (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2 := by
    have h1 := one_sub_tanh_sq_pos (√c * (√c * p.1 + p.2))
    have h2 := one_sub_tanh_sq_le_one (√c * (√c * p.1 + p.2))
    exact sub_nonneg.2 (pow_le_one₀ h1.le h2)
  have hint_f : Integrable (fun p : ℝ × ℝ =>
      1 - (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2)
      ((ℛ).prod (gaussianReal 0 1)) :=
    integrable_of_measurable_bound (M := 1) (by fun_prop) (fun p => by
      rw [abs_of_nonneg (hdiff_nn p)]
      exact sub_le_self _ (sq_nonneg _))
  have hpos_int : 0 < ∫ p : ℝ × ℝ, (1 - (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2)
      ∂(ℛ).prod (gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nn hint_f]
    have hsub : {p : ℝ × ℝ | √c * p.1 + p.2 ≠ 0} ⊆ Function.support
        fun p : ℝ × ℝ => 1 - (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2 := by
      intro p hp
      simp only [Function.mem_support, ne_eq]
      have hne : √c * (√c * p.1 + p.2) ≠ 0 := mul_ne_zero (sqrt_pos.2 hc).ne' hp
      have htne : tanh (√c * (√c * p.1 + p.2)) ≠ 0 := by
        intro h0
        rw [tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
        have hsh := h0.resolve_right (cosh_pos _).ne'
        rw [sinh_eq, div_eq_zero_iff] at hsh
        have := sub_eq_zero.1 (hsh.resolve_right (by norm_num))
        have := exp_injective this
        exact hne (by linarith)
      have hsq : 0 < tanh (√c * (√c * p.1 + p.2)) ^ 2 := sq_pos_of_ne_zero htne
      have hle1 : tanh (√c * (√c * p.1 + p.2)) ^ 2 ≤ 1 := (tanh_sq_lt_one _).le
      have hlt : (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2 < 1 :=
        pow_lt_one₀ (one_sub_tanh_sq_pos _).le (by linarith) two_ne_zero
      intro he0; linarith
    have hmeas_pos := rademacher_prod_ne_zero_pos (c := c)
    exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
  have hint_g : Integrable
      (fun p : ℝ × ℝ => (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2)
      ((ℛ).prod (gaussianReal 0 1)) := by
    exact ((integrable_const (1 : ℝ)).sub hint_f).congr
      (.of_forall fun p => by simp)
  have := integral_sub (integrable_const (1 : ℝ)) hint_g
  simp only [integral_const, probReal_univ, one_smul] at this
  linarith

/-- **Exercise 8.2 (model 1), subcritical uniqueness:** for `0 ≤ lam ≤ 1` and `m ≥ 0`, the only
solution of `m = q(lam * m)` for the Rademacher prior is `m = 0`. -/
theorem rademacher_selfConsistent_eq_zero_of_le_one {lam m : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hm : 0 ≤ m) (heq : m = scalarChannelOverlap ℛ (lam * m)) :
    m = 0 := by
  by_contra hm0
  have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  by_cases hl0 : lam = 0
  · subst hl0
    rw [zero_mul, scalarChannelOverlap_rademacher_zero] at heq
    exact hm0 heq
  · have hlpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl0)
    set s := lam * m
    have hs : 0 < s := mul_pos hlpos hmpos
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (scalarChannelOverlap ℛ)
      (fun t => ∫ p : ℝ × ℝ, scalarChannelPosteriorVar ℛ t (√t * p.1 + p.2) ^ 2
        ∂(ℛ).prod (gaussianReal 0 1))
      hs (continuousOn_scalarChannelOverlap_rademacher.mono Icc_subset_Ici_self)
      fun t ht => (hasDerivAt_scalarChannelOverlap_posteriorVar (R := 1)
        ae_abs_le_one_rademacher ht.1)
    rw [scalarChannelOverlap_rademacher_zero, sub_zero, sub_zero, eq_div_iff hs.ne'] at hmv
    have hlt1 : ∫ p : ℝ × ℝ, scalarChannelPosteriorVar ℛ c (√c * p.1 + p.2) ^ 2
        ∂(ℛ).prod (gaussianReal 0 1) < 1 := by
      have hvar (p : ℝ × ℝ) : scalarChannelPosteriorVar ℛ c (√c * p.1 + p.2) ^ 2 =
          (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2 := by
        rw [scalarChannelPosteriorVar_rademacher hc.1.le]
      simp_rw [hvar]
      exact integral_one_sub_tanh_sq_sq_lt_one hc.1
    have : scalarChannelOverlap ℛ s < s := by
      rw [← hmv]; exact mul_lt_of_lt_one_left hs hlt1
    linarith [mul_le_of_le_one_left hmpos.le hlam1]

/-- The Rademacher overlap is strictly below its maximal value `1`. -/
private theorem scalarChannelOverlap_rademacher_lt_one (s : ℝ) : scalarChannelOverlap ℛ s < 1 := by
  rw [scalarChannelOverlap_rademacher_eq]
  have hdiff_pos (p : ℝ × ℝ) :
      0 < 1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2 :=
    one_sub_tanh_sq_pos _
  have hdiff_nn (p : ℝ × ℝ) : 0 ≤ 1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2 :=
    (hdiff_pos p).le
  have hint : Integrable (fun p : ℝ × ℝ =>
      1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2)
      ((ℛ).prod (gaussianReal 0 1)) :=
    integrable_of_measurable_bound (M := 1) (by fun_prop) (fun p => by
      rw [abs_of_nonneg (hdiff_nn p)]; exact one_sub_tanh_sq_le_one _)
  have hp : 0 < ∫ p : ℝ × ℝ, (1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2)
      ∂(ℛ).prod (gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nn hint]
    have : Function.support (fun p : ℝ × ℝ =>
        1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2) = Set.univ := by
      ext p
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hdiff_pos p).ne'
    rw [this, measure_univ]; exact zero_lt_one
  have htanh : Integrable (fun p : ℝ × ℝ =>
      tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2) ((ℛ).prod (gaussianReal 0 1)) :=
    ((integrable_const (1 : ℝ)).sub hint).congr (.of_forall fun p => by simp)
  have hsub := integral_sub (integrable_const (1 : ℝ)) htanh
  simp only [integral_const, probReal_univ, one_smul] at hsub
  linarith

/-- The mean of the squared Rademacher posterior variance is continuous in the SNR on `[0, ∞)`. -/
private theorem continuousOn_integral_one_sub_tanh_sq_sq :
    ContinuousOn (fun t : ℝ => ∫ p : ℝ × ℝ, (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2
      ∂(ℛ).prod (gaussianReal 0 1)) (Ici 0) :=
  continuousOn_of_dominated (s := Ici 0)
    (fun t _ => (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2).aestronglyMeasurable)
    (fun t _ => .of_forall fun p => by
      have h1 := (one_sub_tanh_sq_pos (√t * (√t * p.1 + p.2))).le
      have h2 := one_sub_tanh_sq_le_one (√t * (√t * p.1 + p.2))
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ h1 h2)
    (integrable_const (1 : ℝ))
    (.of_forall fun p => (by fun_prop : Continuous fun t =>
      (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2).continuousOn)

/-- **Exercise 8.2 (model 1), supercritical existence:** for `1 < lam`, there exists
`m ∈ Ioo 0 1` solving `m = q(lam * m)` for the Rademacher prior. -/
theorem exists_pos_rademacher_selfConsistent_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ∃ m ∈ Set.Ioo 0 1, m = scalarChannelOverlap ℛ (lam * m) := by
  have hlam0 : 0 < lam := by linarith
  -- q'(t) → 1 as t → 0⁺ by dominated convergence.
  set q' : ℝ → ℝ := fun t =>
    ∫ p : ℝ × ℝ, (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2
      ∂(ℛ).prod (gaussianReal 0 1)
  have hq'_cont : ContinuousOn q' (Ici 0) := continuousOn_integral_one_sub_tanh_sq_sq
  have hq'0 : q' 0 = 1 := by
    change ∫ p : ℝ × ℝ, (1 - tanh (√0 * (√0 * p.1 + p.2)) ^ 2) ^ 2
      ∂(ℛ).prod (gaussianReal 0 1) = 1
    simp
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  obtain ⟨δ, hδ_pos, hδ_gt⟩ := Metric.continuousWithinAt_iff.1
    (hq'_cont 0 (mem_Ici.2 le_rfl)) (1 - lam⁻¹) (by linarith)
  set m₁ : ℝ := min (1 / 2) (δ / (2 * lam))
  have hm₁_pos : 0 < m₁ := lt_min (by norm_num) (by positivity)
  have hm₁_lt : m₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (scalarChannelOverlap ℛ) q'
    (mul_pos hlam0 hm₁_pos)
    (continuousOn_scalarChannelOverlap_rademacher.mono Icc_subset_Ici_self)
    fun t ht => ((hasDerivAt_scalarChannelOverlap_posteriorVar (R := 1)
      ae_abs_le_one_rademacher ht.1).congr_deriv (integral_congr_ae (.of_forall fun p => by
        dsimp only; rw [scalarChannelPosteriorVar_rademacher ht.1.le])))
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    calc c < lam * m₁ := hc.2
      _ ≤ lam * (δ / (2 * lam)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hlam0.le
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have hqc_gt : lam⁻¹ < q' c := by
    have hd := hδ_gt hc.1.le hc_dist
    rw [Real.dist_eq, hq'0] at hd
    linarith [(abs_lt.1 hd).1]
  rw [scalarChannelOverlap_rademacher_zero, sub_zero, sub_zero,
    eq_div_iff (mul_pos hlam0 hm₁_pos).ne'] at hmv
  have hg1_pos : 0 < scalarChannelOverlap ℛ (lam * m₁) - m₁ := by
    rw [← hmv]
    have : 1 < q' c * lam := by
      have := mul_lt_mul_of_pos_right hqc_gt hlam0
      rwa [inv_mul_cancel₀ hlam0.ne'] at this
    have := mul_lt_mul_of_pos_left this hm₁_pos
    linarith
  have hg2_nonpos : scalarChannelOverlap ℛ (lam * 1) - 1 ≤ 0 := by
    linarith [scalarChannelOverlap_rademacher_lt_one (lam * 1)]
  set g : ℝ → ℝ := fun m => scalarChannelOverlap ℛ (lam * m) - m
  have hg_cont : ContinuousOn g (Icc m₁ 1) :=
    ((continuousOn_scalarChannelOverlap_rademacher.comp (by fun_prop)
      fun m (hm : m ∈ Icc m₁ 1) => mul_nonneg hlam0.le (hm₁_pos.le.trans hm.1))).sub
      continuousOn_id
  obtain ⟨m, hm, hmz⟩ :=
    intermediate_value_Icc' hm₁_lt.le hg_cont ⟨hg2_nonpos, hg1_pos.le⟩
  refine ⟨m, ⟨lt_of_lt_of_le hm₁_pos hm.1, ?_⟩, by dsimp only [g] at hmz; linarith⟩
  by_contra h1; push Not at h1
  have hm_eq : m = 1 := le_antisymm hm.2 h1
  subst hm_eq
  have := scalarChannelOverlap_rademacher_lt_one (lam * 1)
  dsimp only [g] at hmz; linarith

/-- **Exercise 8.2 (model 1), exact Rademacher phase transition:** the self-consistent equation
`m = q(lam * m)` has a positive solution iff `lam > 1`. -/
theorem exists_pos_rademacher_selfConsistent_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∃ m > 0, m = scalarChannelOverlap ℛ (lam * m)) ↔ 1 < lam := by
  constructor
  · rintro ⟨m, hm, heq⟩
    by_contra hle; push Not at hle
    exact hm.ne' (rademacher_selfConsistent_eq_zero_of_le_one hlam hle hm.le heq)
  · intro h1
    obtain ⟨m, hm, heq⟩ := exists_pos_rademacher_selfConsistent_of_one_lt h1
    exact ⟨m, hm.1, heq⟩

end RademacherTransition

end ProbabilityTheory
