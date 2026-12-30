/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.PositiveDensity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.CompProd
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.EquivalentLaws
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.Girsanov
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.RelativeEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.Process.TimeMeasure

/-!
# The Gaussian transport-entropy inequality by stochastic calculus

Let `W` be a Brownian motion under `P`, and let `ν` be a law on the real line with the same null
sets as `μ = N(0, T)`. Under `Q = (dν / dμ) (W T) P` the variable `W T` has the law `ν`. The density
is a stochastic exponential `exp (∫ H dW - 1 / 2 ∫ H² ds)`, so under `Q` the process `W - ∫ H ds` is
a Brownian motion. This gives

* a coupling of `ν` and `μ`, namely `W T` and `W T - ∫₀ᵀ H ds`, with the cost
  `W₂ (ν, μ)² ≤ T E_Q ∫₀ᵀ H² ds`;
* the relative entropy `D (ν ‖ μ) = 1 / 2 E_Q ∫₀ᵀ H² ds`.

Together these are the `T₂` inequality `W₂ (ν, N(0, T))² ≤ 2 T D (ν ‖ N(0, T))`. The case of a law
`ν ≪ μ` whose density has zeros follows by approximation; for it the representation of the density
by a stochastic exponential is false. A proof for log-concave measures without stochastic calculus
is in `LeanMachineLearning.ForMathlib.Probability.LogSobolevTransport`.

## Main results

* `TauCeti.Probability.exists_rnDeriv_ae_eq_stochasticExponential_iff`: the density is a stochastic
  exponential if and only if `N(0, T) ≪ ν`.
* `TauCeti.Probability.not_exists_rnDeriv_cond_Ici_ae_eq_stochasticExponential`: it is not one for
  `N(0, T)` conditioned on a half line.
* `TauCeti.Probability.IsItoIntegral.wassersteinEDist_sq_map_gaussianReal_le`: the coupling.
* `TauCeti.Probability.IsItoIntegral.klDiv_gaussianReal_eq`: the entropy.
* `TauCeti.Probability.wassersteinEDist_two_sq_gaussianReal_le`: the `T₂` inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **The transport cost of a drift.** Under `dQ = ℰ(∫ H dW)_T dP`, the law of `W_T` is within
`T E_Q ∫ H²` of the law `N(0, T)` in squared quadratic Wasserstein distance: couple `W_T` with
`W_T - ∫ H`. -/
theorem IsItoIntegral.wassersteinEDist_sq_map_gaussianReal_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1) :
    letI Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)
    wassersteinEDist 2 (Q.map (W T)) (gaussianReal 0 T) ^ 2 ≤
      T * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod Q := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)
  have hint : Integrable (stochasticExponential I H T) P := .of_integral_ne_zero (h1 ▸ one_ne_zero)
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hint.2
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hY := (hI.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one hW h1).hasLaw_eval T
  simp only [min_self] at hY
  have hWm : AEMeasurable (W T) Q := (hW.hasLaw_eval T).aemeasurable.mono_ac hQP
  have hHm : Measurable fun p : ℝ≥0 × Ω ↦ H p.1 p.2 :=
    (hI.isStronglyPredictable.mono (Filtration.predictable_le_prod _)).measurable
  have hle := wassersteinEDist_le
    (isCoupling_map_prodMk_of_aemeasurable hWm hY.aemeasurable rfl hY.map_eq) 2
  refine (pow_le_pow_left hle 2).trans ?_
  rw [eLpNorm_two_sq_eq_lintegral measurable_edist.aestronglyMeasurable,
    lintegral_map' (by fun_prop) (hWm.prodMk hY.aemeasurable),
    lintegral_prod_symm _ (hHm.eNorm.pow_const 2).aemeasurable,
    ← lintegral_const_mul _ (hHm.eNorm.pow_const 2).lintegral_prod_left']
  refine lintegral_mono fun ω ↦ ?_
  simp only [eDist_eq_eNorm_sub, sub_sub_cancel, eNorm_eq_self]
  exact (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans
    (sq_lintegral_timeMeasure_le T _)

/-- If `ν` has the density `f` with respect to `N(0, T)`, then `W T` has the law `ν` under
`f (W T) P`, and `f (W T)` has mean one. -/
private theorem map_withDensity_rnDeriv_comp (hW : IsPreBrownianReal W P) (hm : Measurable (W T))
    (hν : ν ≪ gaussianReal 0 T) :
    (P.withDensity (ν.rnDeriv (gaussianReal 0 T) ∘ W T)).map (W T) = ν ∧
      ∫ ω, (ν.rnDeriv (gaussianReal 0 T) (W T ω)).toReal ∂P = 1 := by
  have hlaw := (hW.hasLaw_eval T).map_eq
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.map_withDensity_comp hm (Measure.measurable_rnDeriv _ _), hlaw]
    exact Measure.withDensity_rnDeriv_eq _ _ hν
  · rw [← integral_map (f := fun x ↦ (ν.rnDeriv (gaussianReal 0 T) x).toReal) hm.aemeasurable
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable, hlaw,
      Measure.integral_toReal_rnDeriv hν, probReal_univ]

/-- **Which laws come from a drift.** Let `ν ≪ N(0, T)`. The density of `ν`, evaluated at the
Brownian motion at time `T`, is a stochastic exponential if and only if `N(0, T) ≪ ν`, that is, if
the density does not vanish on a set of positive measure. -/
theorem exists_rnDeriv_ae_eq_stochasticExponential_iff (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) (hν : ν ≪ gaussianReal 0 T) :
    (∃ H I : ℝ≥0 → Ω → ℝ, IsItoIntegral (Filtration.natural W hmeas) P W H I ∧
      (fun ω ↦ (ν.rnDeriv (gaussianReal 0 T) (W T ω)).toReal) =ᵐ[P]
        stochasticExponential I H T) ↔ gaussianReal 0 T ≪ ν := by
  have hlaw := (hW.hasLaw_eval T).map_eq
  have hf := Measure.measurable_rnDeriv ν (gaussianReal 0 T)
  constructor
  · rintro ⟨H, I, -, h⟩
    rw [← Measure.withDensity_rnDeriv_eq _ _ hν]
    refine withDensity_absolutelyContinuous' hf.aemeasurable ?_
    rw [← hlaw, ae_map_iff (hmeas T).measurable.aemeasurable (by
      rw [hlaw]
      exact (hf (measurableSet_singleton 0)).compl)]
    filter_upwards [h] with ω hω h0
    rw [hlaw] at h0
    exact (stochasticExponential_pos I H T ω).ne (by rw [← hω, h0, ENNReal.toReal_zero])
  · intro hν'
    have hm : StronglyMeasurable[Filtration.natural W hmeas T] fun ω ↦
        (ν.rnDeriv (gaussianReal 0 T) (W T ω)).toReal :=
      (hf.ennreal_toReal.comp
        ((Filtration.stronglyAdapted_natural hmeas) T).measurable).stronglyMeasurable
    refine exists_eq_stochasticExponential hW hmeas hm.aestronglyMeasurable ?_
      (map_withDensity_rnDeriv_comp hW (hmeas T).measurable hν).2
    refine ae_of_ae_map (p := fun x ↦ 0 < (ν.rnDeriv (gaussianReal 0 T) x).toReal)
      (hmeas T).measurable.aemeasurable ?_
    rw [hlaw]
    filter_upwards [Measure.rnDeriv_pos' hν', Measure.rnDeriv_lt_top ν _] with x h1 h2
    exact ENNReal.toReal_pos h1.ne' h2.ne

/-- **A law without such a representation.** The law `N(0, T)` conditioned on the half line `[0, ∞)`
is absolutely continuous with respect to `N(0, T)`, but its density is not a stochastic exponential,
because it vanishes on the negative half line. -/
theorem not_exists_rnDeriv_cond_Ici_ae_eq_stochasticExponential (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) (hT : T ≠ 0) :
    ¬ ∃ H I : ℝ≥0 → Ω → ℝ, IsItoIntegral (Filtration.natural W hmeas) P W H I ∧
      (fun ω ↦ (((gaussianReal 0 T)[|Ici 0]).rnDeriv (gaussianReal 0 T) (W T ω)).toReal) =ᵐ[P]
        stochasticExponential I H T := by
  have hac := gaussianReal_absolutelyContinuous' 0 hT
  have h0 : gaussianReal 0 T (Ici 0) ≠ 0 := fun h ↦ by simpa using hac h
  have := cond_isProbabilityMeasure h0
  rw [exists_rnDeriv_ae_eq_stochasticExponential_iff hW hmeas cond_absolutelyContinuous]
  intro h
  have h1 : (gaussianReal 0 T)[|Ici 0] (Iio 0) = 0 := by
    rw [cond_apply measurableSet_Ici, Ici_inter_Iio, Ico_self]
    rw [measure_empty, mul_zero]
  simpa using hac (h h1)
namespace IsItoIntegral

/-- If the density of `ν` at `W T` is a stochastic exponential, then the exponential has mean one,
and it is the density of a measure under which `W T` has the law `ν`. -/
private theorem withDensity_stochasticExponential_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hm : Measurable (W T)) (hν : ν ≪ gaussianReal 0 T)
    (h : (fun ω ↦ (ν.rnDeriv (gaussianReal 0 T) (W T ω)).toReal) =ᵐ[P]
      stochasticExponential I H T) :
    ∫ ω, stochasticExponential I H T ω ∂P = 1 ∧
      P.withDensity (fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) =
        P.withDensity (ν.rnDeriv (gaussianReal 0 T) ∘ W T) := by
  refine ⟨(integral_congr_ae h).symm.trans
    (map_withDensity_rnDeriv_comp hW.toIsPreBrownianReal hm hν).2, withDensity_congr_ae ?_⟩
  have h2 : ∀ᵐ ω ∂P, ν.rnDeriv (gaussianReal 0 T) (W T ω) < ∞ :=
    ae_of_ae_map (p := fun x ↦ ν.rnDeriv (gaussianReal 0 T) x < ∞) hm.aemeasurable (by
      rw [(hW.hasLaw_eval T).map_eq]
      exact Measure.rnDeriv_lt_top ν _)
  filter_upwards [h, h2] with ω h3 h4
  rw [← h3, ENNReal.ofReal_toReal h4.ne]
  rfl

/-- **The entropy is the energy of the drift.** If the density of `ν ≪ N(0, T)` at `W T` is the
stochastic exponential of `∫ H dW`, then `D (ν ‖ N(0, T)) = 1 / 2 E_Q ∫₀ᵀ H² ds`, where `Q` has this
density with respect to `P`. Both sides may be infinite. -/
theorem klDiv_gaussianReal_eq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hm : Measurable (W T)) (hν : ν ≪ gaussianReal 0 T)
    (h : (fun ω ↦ (ν.rnDeriv (gaussianReal 0 T) (W T ω)).toReal) =ᵐ[P]
      stochasticExponential I H T) :
    klDiv ν (gaussianReal 0 T) = (∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω))) / 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨h1, hQ⟩ := withDensity_stochasticExponential_eq hW hm hν h
  rw [← hI.klDiv_withDensity_stochasticExponential hW h1, hQ]
  have : IsFiniteMeasure (P.withDensity (ν.rnDeriv (gaussianReal 0 T) ∘ W T)) :=
    hQ ▸ isFiniteMeasure_withDensity_ofReal (Integrable.of_integral_ne_zero (h1 ▸ one_ne_zero)).2
  have he := klDiv_withDensity_comp_map (ν := P) (Measure.measurable_rnDeriv ν (gaussianReal 0 T))
    hm
  rwa [(map_withDensity_rnDeriv_comp hW.toIsPreBrownianReal hm hν).1,
    (hW.hasLaw_eval T).map_eq] at he

end IsItoIntegral

/-- **The Gaussian `T₂` inequality.** For each law `ν ≪ N(0, T)`,
`W₂ (ν, N(0, T))² ≤ 2 T D (ν ‖ N(0, T))`. The proof represents `ν` as the law at time `T` of a
Brownian motion with a drift. -/
theorem wassersteinEDist_two_sq_gaussianReal_le (T : ℝ≥0) (hν : ν ≪ gaussianReal 0 T) :
    wassersteinEDist 2 ν (gaussianReal 0 T) ^ 2 ≤ 2 * T * klDiv ν (gaussianReal 0 T) := by
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 T, inferInstance⟩
  have hlsc : LowerSemicontinuous fun ν : ProbabilityMeasure ℝ ↦
      wassersteinEDist 2 (ν : Measure ℝ) (gaussianReal 0 T) ^ 2 :=
    (ENNReal.continuous_pow 2).comp_lowerSemicontinuous
      ((lowerSemicontinuous_wassersteinEDist 2).comp (g := fun ν ↦ (ν, γ)) (by fun_prop))
      fun _ _ h ↦ pow_le_pow_left h 2
  refine le_mul_klDiv_of_forall_equivalent hlsc (fun ν hν hν' ↦ ?_) (ν := ⟨ν, inferInstance⟩) hν
  have hW := isPreBrownianReal_eval_wienerMeasure
  have hm (t : ℝ≥0) : StronglyMeasurable fun ω : C(ℝ≥0, ℝ) ↦ ω t :=
    (ContinuousMap.measurable_eval t).stronglyMeasurable
  obtain ⟨H, I, hI, h⟩ := (exists_rnDeriv_ae_eq_stochasticExponential_iff hW hm hν).2 hν'
  have hWf := hW.isFilteredPreBrownianReal_natural hm
  obtain ⟨h1, hQ⟩ := IsItoIntegral.withDensity_stochasticExponential_eq hWf (hm T).measurable hν h
  have hc := hI.wassersteinEDist_sq_map_gaussianReal_le hWf h1
  rw [hI.klDiv_gaussianReal_eq hWf (hm T).measurable hν h, mul_right_comm, mul_comm (2 : ℝ≥0∞)]
  rw [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_comm]
  rw [hQ, (map_withDensity_rnDeriv_comp hW (hm T).measurable hν).1] at hc
  rwa [hQ]

end TauCeti.Probability
