/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Girsanov
import LeanMachineLearning.ForMathlib.Probability.ConvergingDensities
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.Integral.Ito.Energy
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.Process.TimeIntegral

/-!
# Girsanov's theorem for a stochastic exponential with mean one

Tau Ceti proves Girsanov's theorem for bounded integrands `H`. Here the only assumption is the
necessary one, that the stochastic exponential at time `T` has mean one, so that it is the density
of a probability measure. The integrand is cut off where `|H| > n`. The new stochastic exponentials
have mean one and converge almost surely along a subsequence, so by Scheffé's lemma the laws of the
increments pass to the limit.

## Main results

* `TauCeti.Probability.IsItoIntegral.exists_isItoIntegral_truncation`: Itô integrals of truncated
  integrands converge in probability.
* `TauCeti.Probability.IsItoIntegral.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one`:
  Girsanov's theorem.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11 (b).
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **Truncated integrands.** Replacing `H` by `0` where `|H| > n` gives Itô integrals which
converge in probability to `∫ H dW` at each time `T`. -/
theorem exists_isItoIntegral_truncation (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (T : ℝ≥0) :
    ∃ J : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n : ℕ, IsItoIntegral ℱ P W (fun t ω ↦ (Icc (-n : ℝ) n).indicator id (H t ω)) (J n)) ∧
      TendstoInMeasure P (fun n ↦ J n T) atTop (I T) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let g (n : ℕ) : ℝ → ℝ := (Icc (-n : ℝ) n).indicator id
  have hg (n : ℕ) : Measurable (g n) := measurable_id.indicator measurableSet_Icc
  have hgle (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ ‖x‖ := norm_indicator_le_norm_self id x
  have hglim (x : ℝ) : ∀ᶠ n : ℕ in atTop, g n x = x := by
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
    exact indicator_of_mem (abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))) id
  have hmem (n : ℕ) (ω : Ω) (S : ℝ≥0) (h : MemLp (H · ω) 2 (timeMeasure S)) :
      MemLp (fun t ↦ g n (H t ω)) 2 (timeMeasure S) :=
    h.of_le ((hg n).comp_aemeasurable h.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (.of_forall fun t ↦ hgle n _)
  have hloc (n : ℕ) : LocallyBrownianIntegrable ℱ P fun t ω ↦ g n (H t ω) := by
    refine ⟨((hg n).comp hI.isStronglyPredictable.measurable).stronglyMeasurable, ?_⟩
    filter_upwards [hI.locallyBrownianIntegrable.ae_memLp] with ω h S
    exact (h S).of_le ((hg n).comp_aemeasurable
      (h S).aestronglyMeasurable.aemeasurable).aestronglyMeasurable (.of_forall fun t ↦ hgle n _)
  choose J hJ _ using fun n ↦ (hloc n).exists_isItoIntegral hW
  have hm (n : ℕ) : Measurable fun ω ↦ ∫⁻ s, ‖g n (H s ω) - H s ω‖ₑ ^ 2 ∂timeMeasure T := by
    have hH := (hI.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
    exact ((((hg n).comp hH).sub hH).eNorm.pow_const 2).lintegral_prod_left'
  have henergy : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫⁻ s, ‖g n (H s ω) - H s ω‖ₑ ^ 2 ∂timeMeasure T) atTop
      (𝓝 0) := by
    filter_upwards [hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω h
    have h2 : ∫⁻ s, ‖H s ω‖ₑ ^ 2 ∂timeMeasure T ≠ ∞ := by
      simpa using ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
        ENNReal.ofNat_ne_top (h T).aestronglyMeasurable).1 (h T).eLpNorm_lt_top).ne
    rw [← lintegral_zero (μ := timeMeasure T)]
    refine tendsto_lintegral_of_dominated_convergence' (fun s ↦ ‖H s ω‖ₑ ^ 2) (fun n ↦ ?_)
      (fun n ↦ .of_forall fun s ↦ ?_) h2 (.of_forall fun s ↦ ?_)
    · exact ((hmem n ω T (h T)).aestronglyMeasurable.sub
        (h T).aestronglyMeasurable).eNorm.pow_const 2
    · refine pow_le_pow_left ?_ 2
      by_cases hs : H s ω ∈ Icc (-n : ℝ) n <;> simp [g, hs]
    · exact tendsto_const_nhds.congr' ((hglim (H s ω)).mono fun n hn ↦ by simp [hn])
  have h := hW.tendstoInMeasure_isItoIntegral_of_energy (l := atTop) (fun n ↦ (hJ n).sub hI) T
    fun δ hδ ↦ tendsto_measure_ge_of_ae_tendsto_zero (.of_forall fun n ↦ (hm n).aemeasurable)
      henergy hδ.ne'
  refine ⟨J, hJ, ?_⟩
  simpa using h.add (tendstoInMeasure_const (I T))

/-- **Girsanov's theorem.** If the stochastic exponential `Z = exp (∫ H dW - 1 / 2 ∫ H² ds)` at time
`T` has mean one, then `W - ∫ H ds`, with the drift stopped at `T`, is a Brownian motion under
`Z P`. No bound on `H` is assumed. -/
theorem isFilteredPreBrownianReal_sub_integral_of_integral_eq_one (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T))
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, hJ, hJT⟩ := hI.exists_isItoIntegral_truncation hW T
  obtain ⟨ns, hns, hJT⟩ := hJT.exists_seq_tendsto_ae
  let G (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := (Icc (-(ns n : ℕ) : ℝ) (ns n)).indicator id (H t ω)
  have hG (n : ℕ) : ∀ᵐ p ∂(timeMeasure T).prod P, |G n p.1 p.2| ≤ ns n := .of_forall fun p ↦ by
    by_cases hp : H p.1 p.2 ∈ Icc (-(ns n : ℕ) : ℝ) (ns n)
    · simpa [G, hp] using abs_le.2 hp
    · simp [G, hp]
  have hpath := hI.locallyBrownianIntegrable.ae_memLp_timeMeasure
  have hWa (t : ℝ≥0) : AEMeasurable (W t) P := (hW.hasLaw_eval t).aemeasurable
  -- the drift is adapted
  have hdrift {K : ℝ≥0 → Ω → ℝ} (hK : IsStronglyPredictable ℱ K) (t : ℝ≥0) :
      Measurable[ℱ t] fun ω ↦ ∫ s, K s ω ∂timeMeasure (min t T) := by
    simp only [timeMeasure_eq_nnvolume_restrict]
    exact ((hK.isStronglyProgressive.integral_Ioc TauCeti.nnvolume 0).stronglyAdapted
      (min t T)).measurable.mono (ℱ.mono (min_le_left _ _)) le_rfl
  have hdriftlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ s, G n s ω ∂timeMeasure (min t T)) atTop
      (𝓝 (∫ s, H s ω ∂timeMeasure (min t T))) := by
    filter_upwards [hpath] with ω h
    exact (tendsto_integral_comp_indicator_Icc (h _).aestronglyMeasurable.aemeasurable
      (F := id) rfl ((h _).integrable one_le_two)).comp hns.tendsto_atTop
  let X (t : ℝ≥0) (ω : Ω) : ℝ := W t ω - ∫ s, H s ω ∂timeMeasure (min t T)
  let Y (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := W t ω - ∫ s, G n s ω ∂timeMeasure (min t T)
  have hX : Adapted ℱ X := fun t ↦ (hW.adapted t).sub (hdrift hI.isStronglyPredictable t)
  have hB (n : ℕ) := (hJ (ns n)).isFilteredPreBrownianReal_sub_integral hW (hG n)
  have key {s t : ℝ≥0} (hst : s ≤ t) := hasLaw_and_indep_withDensity_of_tendsto (ℱ.le s)
    (P := P) (ν := gaussianReal 0 (t - s)) (Y := fun n ↦ Y n t - Y n s) (Y₀ := X t - X s)
    (Z := fun n ↦ stochasticExponential (J (ns n)) (G n) T) (Z₀ := stochasticExponential I H T)
    (fun n ↦ ((hJ (ns n)).memLp_two_stochasticExponential hW (hG n)).integrable one_le_two)
    (.of_integral_ne_zero (h1 ▸ one_ne_zero))
    (fun n ↦ .of_forall fun ω ↦ (stochasticExponential_pos _ _ _ _).le)
    (by
      filter_upwards [hJT, hpath] with ω hJT h
      simp only [stochasticExponential_def]
      exact (Real.continuous_exp.tendsto _).comp (hJT.sub (((tendsto_integral_comp_indicator_Icc
        (h T).aestronglyMeasurable.aemeasurable (F := fun x ↦ x ^ 2) (by simp)
        (h T).integrable_sq).comp hns.tendsto_atTop).div_const 2)))
    (fun n ↦ (hJ (ns n)).integral_stochasticExponential hW (hG n)) h1
    (fun n ↦ (((hB n).adapted t).sub (((hB n).adapted s).mono (ℱ.mono hst) le_rfl)).mono
      (ℱ.le t) le_rfl |>.aemeasurable)
    (((hX t).sub ((hX s).mono (ℱ.mono hst) le_rfl)).mono (ℱ.le t) le_rfl |>.aemeasurable)
    (by
      filter_upwards [hdriftlim t, hdriftlim s] with ω ht hs
      exact (ht.const_sub _).sub (hs.const_sub _))
    (fun n ↦ (hB n).hasLaw_sub_of_le hst) (fun n ↦ (hB n).indep_sub hst)
  refine hX.isFilteredPreBrownianReal (fun t ↦ ?_) fun s t hst ↦ (key hst).2
  refine (tsub_zero t ▸ (key (zero_le (a := t))).1).congr ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hW.eval_zero_ae_eq_zero] with ω hω
  simp [X, hω]

end TauCeti.Probability.IsItoIntegral
