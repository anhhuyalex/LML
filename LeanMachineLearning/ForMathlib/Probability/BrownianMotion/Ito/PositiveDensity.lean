/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
public import TauCeti.Probability.BrownianMotion.Integral.Representation
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSummableIncrements
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityApproximation
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.Formula
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.IntegrandLimit
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.RelativeEntropy
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.BrownianMotion.Integral.Ito.Energy
import TauCeti.Probability.BrownianMotion.Integral.Ito.L2
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.Probability.Process.ContinuousAE
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Positive densities of Brownian motion are stochastic exponentials

Let `η > 0` be a density with mean one that depends on the Brownian path `W` up to the time `T`
only. Then `η = exp (∫₀ᵀ H dW - 1 / 2 ∫₀ᵀ H² ds)` for a predictable process `H`. So every law which
is equivalent to the law of Brownian motion is the law of a Brownian motion with a drift.

If `η` lies between two positive constants, then the martingale `E[η | ℱ t]` is an Itô integral by
the martingale representation theorem, it stays away from zero, and Itô's formula for its logarithm
gives the claim. A general `η` is the limit of such densities `η k`. The relative entropies of the
consecutive densities control the energies of the differences of their integrands, so that by the
Borel-Cantelli lemma the integrands converge along almost every path.

Strict positivity is necessary, because a stochastic exponential is positive.

## Main results

* `TauCeti.Probability.exists_eq_stochasticExponential_of_mem_Icc`: densities between two positive
  constants, where the integrand has finite energy.
* `TauCeti.Probability.exists_eq_stochasticExponential`: all strictly positive densities.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11 (a).
-/

public section

open MeasureTheory Filter Set ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {η : Ω → ℝ}

/-- A density between two positive constants is a stochastic exponential, whose integrand has finite
energy. -/
theorem exists_eq_stochasticExponential_of_mem_Icc (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hηm : AEStronglyMeasurable[Filtration.natural W hmeas T] η P) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ᵐ ω ∂P, η ω ∈ Icc a b) (h1 : ∫ ω, η ω ∂P = 1) :
    ∃ H I : ℝ≥0 → Ω → ℝ, IsItoIntegral (Filtration.natural W hmeas) P W H I ∧
      MemLp (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) 2 ((timeMeasure T).prod P) ∧
      η =ᵐ[P] stochasticExponential I H T := by
  have hWf := hW.isFilteredPreBrownianReal_natural hmeas
  have : IsProbabilityMeasure P := (hWf.hasLaw_eval 0).isProbabilityMeasure
  have hη2 : MemLp η 2 P := by
    refine .of_bound (hηm.mono (Filtration.le _ T)) b (hab.mono fun ω h ↦ ?_)
    rw [Real.norm_of_nonneg (ha.le.trans h.1)]
    exact h.2
  obtain ⟨D, J, hD, -, hJ, hηJ⟩ := hW.exists_isItoIntegral_ae_eq_integral_add hmeas hηm hη2
  rw [h1] at hηJ
  -- the martingale stays above `a`
  have hpos : ∀ᵐ ω ∂P, ∀ t, a ≤ 1 + J (min t T) ω := by
    obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have h (t : ℝ≥0) : ∀ᵐ ω ∂P, a ≤ 1 + J (min t T) ω := by
      have h2 := condExp_mono (m := Filtration.natural W hmeas (min t T)) (μ := P)
        (integrable_const (a - 1)) ((hJ.memLp hWf hD T).integrable one_le_two) (by
          filter_upwards [hab, hηJ] with ω h h'
          linarith only [h.1, h'])
      rw [condExp_const (Filtration.le _ _)] at h2
      filter_upwards [h2, hJ.condExp_ae_eq hWf hD (min_le_right t T)] with ω h3 h4
      rw [h4] at h3
      linarith only [h3]
    filter_upwards [hJ.ae_continuous, (ae_ball_iff hSc).2 fun t _ ↦ h t] with ω hc hS t
    have hcl : IsClosed {t | a ≤ 1 + J (min t T) ω} :=
      isClosed_le continuous_const ((hc.comp (by fun_prop)).const_add 1)
    exact closure_minimal (show S ⊆ _ from fun t ht ↦ hS t ht) hcl (hSd t)
  obtain ⟨H, I, hI, hH, hexp⟩ := (hJ.ite_le_const T).exists_eq_mul_stochasticExponential hWf
    (x₀ := 1) (hpos.mono fun ω h t ↦ ha.trans_le (h t))
  refine ⟨H, I, hI, ?_, ?_⟩
  · refine ((hD.memLp_timeMeasure T).const_mul a⁻¹).of_le
      (hI.isStronglyPredictable.mono (Filtration.predictable_le_prod _)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hH,
      Measure.quasiMeasurePreserving_snd.ae hpos, ae_mem_Ioc_timeMeasure_prod P T] with p h2 h3 h4
    rw [h2, ite_eq_left h4.2, norm_div, norm_mul]
    rw [Real.norm_of_nonneg (inv_nonneg.2 ha.le), Real.norm_of_nonneg (ha.le.trans (h3 p.1)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (h3 p.1)) (norm_nonneg _)
  · filter_upwards [hηJ, hexp] with ω h2 h3
    rw [h2, ← one_mul (stochasticExponential I H T ω), ← h3 T, min_self]

/-- **Approximate stochastic exponentials.** A strictly positive density `η`, measurable with
respect to the Brownian path up to time `T`, is the almost sure limit of stochastic exponentials at
time `T` whose integrands `H k` have consecutive differences of energy at most `4⁻ᵏ` along almost
every path, for all large `k`. -/
private theorem exists_seq_stochasticExponential (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hηm : AEStronglyMeasurable[Filtration.natural W hmeas T] η P) (h0 : ∀ᵐ ω ∂P, 0 < η ω)
    (h1 : ∫ ω, η ω ∂P = 1) :
    ∃ H I : ℕ → ℝ≥0 → Ω → ℝ, (∀ k, IsItoIntegral (Filtration.natural W hmeas) P W (H k) (I k)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ stochasticExponential (I k) (H k) T ω) atTop (𝓝 (η ω))) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∫⁻ s, ‖H (k + 1) s ω - H k s ω‖ₑ ^ 2 ∂timeMeasure T <
        ENNReal.ofReal ((1 / 4) ^ k) := by
  have hWf := hW.isFilteredPreBrownianReal_natural hmeas
  have : IsProbabilityMeasure P := (hWf.hasLaw_eval 0).isProbabilityMeasure
  have hη : Integrable η P := .of_integral_ne_zero (h1 ▸ one_ne_zero)
  obtain ⟨φ, hφc, hφ, hφ1, hφη, hφl, hφlim⟩ := exists_seq_density hη h0 h1
  choose a b ha hab using hφ
  choose H I hI hH hexp using fun k ↦ exists_eq_stochasticExponential_of_mem_Icc hW hmeas
    ((hφc k).comp_aestronglyMeasurable hηm) (ha k) (.of_forall fun ω ↦ hab k (η ω)) (hφ1 k)
  let E (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∫⁻ s, ‖H (k + 1) s ω - H k s ω‖ₑ ^ 2 ∂timeMeasure T
  let Q := P.withDensity fun ω ↦ ENNReal.ofReal (η ω)
  have hE (k : ℕ) : Q {ω | ENNReal.ofReal ((1 / 4) ^ k) ≤ E k ω} ≤
      ENNReal.ofReal (5 * (1 / 4) ^ k) := by
    have h16 : ((1 / 4 : ℝ) ^ k) ^ 2 = (1 / 16) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h := (hI k).withDensity_energy_sub_ge_le hWf (hI (k + 1))
      ((integral_congr_ae (hexp k)).symm.trans (hφ1 k)) (hH k) (hH (k + 1)) (b := b k)
      ((hexp k).mono fun ω h ↦ h ▸ (hab k (η ω)).2) hη (r := (1 / 4) ^ k) (by positivity)
      (by
        rw [h16]
        refine (integral_congr_ae ?_).trans_le (hφl k)
        filter_upwards [hexp k, hexp (k + 1)] with ω h2 h3
        rw [← h2, ← h3])
      (by
        rw [h16]
        refine (integral_congr_ae ?_).trans_le (hφη k)
        filter_upwards [hexp k] with ω h2
        rw [← h2])
    simp only [E, fun s ω ↦ eNorm_sub_rev (H (k + 1) s ω) (H k s ω)]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) < (1 / 4) ^ k := by positivity
    nlinarith only [this, h0]
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous' hη.aemeasurable.ennreal_ofReal
    (h0.mono fun ω h ↦ (ENNReal.ofReal_pos.2 h).ne')
  have hEv : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, E k ω < ENNReal.ofReal ((1 / 4) ^ k) := by
    have hs : Summable fun k ↦ 5 * (1 / 4 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 5
    exact hPQ.ae_le ((ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
      (tsum_le_tsum hE))).mono fun ω h ↦ h.mono fun k hk ↦ not_le.1 hk)
  refine ⟨H, I, hI, ?_, hEv⟩
  filter_upwards [hφlim, ae_all_iff.2 hexp] with ω h2 h3
  exact h2.congr h3

/-- **Strictly positive densities are stochastic exponentials.** Let `η > 0` be a density that is
measurable with respect to the Brownian path up to the time `T`. Then
`η = exp (∫ H dW - 1/2 ∫ H² ds)` for a predictable `H`. -/
theorem exists_eq_stochasticExponential (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hηm : AEStronglyMeasurable[Filtration.natural W hmeas T] η P) (h0 : ∀ᵐ ω ∂P, 0 < η ω)
    (h1 : ∫ ω, η ω ∂P = 1) :
    ∃ H I : ℝ≥0 → Ω → ℝ, IsItoIntegral (Filtration.natural W hmeas) P W H I ∧
      η =ᵐ[P] stochasticExponential I H T := by
  have hWf := hW.isFilteredPreBrownianReal_natural hmeas
  have : IsProbabilityMeasure P := (hWf.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨H, I, hI, hη, hE⟩ := exists_seq_stochasticExponential hW hmeas hηm h0 h1
  have hHm (k : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ H k p.1 p.2 :=
    ((hI k).isStronglyPredictable.mono (Filtration.predictable_le_prod _)).measurable
  have hH2 : ∀ᵐ ω ∂P, ∀ k, MemLp (H k · ω) 2 (timeMeasure T) :=
    ae_all_iff.2 fun k ↦ (hI k).locallyBrownianIntegrable.ae_memLp_timeMeasure.mono fun ω h ↦ h T
  obtain ⟨K, hK, hKlim⟩ := exists_locallyBrownianIntegrable_tendsto (P := P) (T := T)
    (fun k ↦ (hI k).isStronglyPredictable) hH2 (by
      filter_upwards [hE, hH2] with ω h2 h3
      refine ENNReal.tsum_ne_top_of_eventually_sq_le
        (fun k ↦ ((h3 (k + 1)).sub (h3 k)).eLpNorm_ne_top) (h2.mono fun k hk ↦ ?_)
      rw [eLpNorm_two_sq_eq_lintegral ((h3 _).sub (h3 _)).aestronglyMeasurable]
      exact hk.le)
  obtain ⟨J, hJ, -⟩ := hK.exists_isItoIntegral hWf
  refine ⟨K, J, hJ, ?_⟩
  -- the Itô integrals converge in probability
  have hIJ : TendstoInMeasure P (fun k ↦ (I k - J) T) atTop fun _ ↦ 0 := by
    refine hWf.tendstoInMeasure_isItoIntegral_of_energy (fun k ↦ (hI k).sub hJ) T fun δ hδ ↦ ?_
    refine tendsto_measure_ge_of_ae_tendsto_zero (.of_forall fun k ↦ ?_) ?_ hδ.ne'
    · have hKm : Measurable fun p : ℝ≥0 × Ω ↦ K p.1 p.2 :=
        (hK.isStronglyPredictable.mono (Filtration.predictable_le_prod _)).measurable
      exact (((hHm k).sub hKm).eNorm.pow_const 2).lintegral_prod_left'.aemeasurable
    · filter_upwards [hKlim, hH2, hK.ae_memLp_timeMeasure] with ω h2 h3 h4
      have h5 := ((ENNReal.continuous_pow 2).tendsto _).comp h2
      rw [zero_pow two_ne_zero] at h5
      refine h5.congr fun k ↦ ?_
      exact eLpNorm_two_sq_eq_lintegral ((h3 k).sub (h4 T)).aestronglyMeasurable
  obtain ⟨ns, hns, hIJ'⟩ := hIJ.exists_seq_tendsto_ae
  filter_upwards [hη, hIJ', hKlim, hH2, hK.ae_memLp_timeMeasure] with ω h3 h4 h5 h6 h7
  have h11 := (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (h7 T) h6 h5).comp hns.tendsto_atTop
  simp only [Function.comp_def, Real.norm_eq_abs, sq_abs] at h11
  have h12 : Tendsto (fun i ↦ I (ns i) T ω) atTop (𝓝 (J T ω)) := by
    simpa using h4.add_const (J T ω)
  refine tendsto_nhds_unique (h3.comp hns.tendsto_atTop) ?_
  simp only [Function.comp_def, stochasticExponential_def]
  exact (Real.continuous_exp.tendsto _).comp (h12.sub (h11.div_const 2))

end TauCeti.Probability
