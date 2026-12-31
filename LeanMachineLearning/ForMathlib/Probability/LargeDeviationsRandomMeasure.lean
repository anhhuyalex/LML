/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.GartnerEllisTestFunctions
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Probability.LargeDeviations.Weak
import Mathlib.Probability.Moments.Variance

/-!
# Large deviations of random probability measures

Let `μ i` be laws on the space of the probability measures on `X`, with the topology of weak
convergence. The integrals of the bounded continuous functions induce this topology and are linear
in the function, so `ProbabilityTheory.hasLDP_iSup_ofReal_sub` applies: if the scaled logarithmic
moments of `ν ↦ ∫ g dν` converge to `Λ g` for every bounded continuous `g`, if `Λ` is differentiable
along lines, and if the laws are exponentially tight, then the large deviation principle holds with
the rate `ν ↦ sup_g (∫ g dν - Λ g)`.

The laws are exponentially tight if the integral `∫ V dν` of one function `V` with relatively
compact sublevel sets is large only with exponentially small probability.

## Main results

* `MeasureTheory.ProbabilityMeasure.isInducing_integral`: the weak topology is induced by the
  integrals of the bounded continuous functions.
* `ProbabilityTheory.isExponentiallyTight_of_lintegral`: the criterion for exponential tightness.
* `ProbabilityTheory.hasLDP_probabilityMeasure`: the large deviation principle.
* `ProbabilityTheory.isGoodRateFunction_probabilityMeasure`: the rate function is good.
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti.Probability Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The integral of a bounded continuous function against a probability measure, as a linear map in
the function. -/
noncomputable def ProbabilityMeasure.integralLinearMap :
    (X →ᵇ ℝ) →ₗ[ℝ] ProbabilityMeasure X → ℝ where
  toFun g ν := ∫ x, g x ∂(ν : Measure X)
  map_add' g h := funext fun _ => integral_add (g.integrable _) (h.integrable _)
  map_smul' c _ := funext fun _ => integral_const_mul c _

@[simp]
theorem ProbabilityMeasure.integralLinearMap_apply (g : X →ᵇ ℝ) (ν : ProbabilityMeasure X) :
    ProbabilityMeasure.integralLinearMap g ν = ∫ x, g x ∂(ν : Measure X) := rfl

/-- The topology of weak convergence is induced by the integrals of the bounded continuous
functions. -/
theorem ProbabilityMeasure.isInducing_integral :
    IsInducing fun (ν : ProbabilityMeasure X) (g : X →ᵇ ℝ) => ∫ x, g x ∂(ν : Measure X) :=
  isInducing_iff_nhds.2 fun _ => le_antisymm
    (tendsto_iff_comap.1 (tendsto_pi_nhds.2
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id)))
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto (μs := id).2
      (tendsto_pi_nhds.1 tendsto_comap))

end MeasureTheory

namespace ProbabilityTheory

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
  {μ : ι → Measure (ProbabilityMeasure X)} {Λ : (X →ᵇ ℝ) → ℝ}

/-- **Exponential tightness of random probability measures.** Let `V` have relatively compact
sublevel sets. If for every `L` there is an `r` such that `∫ V dν > r` has at most the probability
`exp (- L / ε i)` on the exponential scale, then the laws are exponentially tight. -/
theorem isExponentiallyTight_of_lintegral [T2Space X] [BorelSpace X] {V : X → ℝ≥0∞}
    (hV : Measurable V)
    (hK : ∀ r : ℝ≥0, ∃ K, IsCompact K ∧ {x | V x ≤ r} ⊆ K)
    (h : ∀ L : ℝ, ∃ r : ℝ≥0, limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (μ i {ν | r < ∫⁻ x, V x ∂(ν : Measure X)})) l ≤ -(L : EReal)) :
    IsExponentiallyTight l ε μ := by
  refine isExponentiallyTight_iff.2 fun L => ?_
  obtain ⟨r, hr⟩ := h L
  set S : Set (ProbabilityMeasure X) := {ν | ∫⁻ x, V x ∂(ν : Measure X) ≤ r}
  refine ⟨closure S, isCompact_closure_of_isTightMeasureSet ?_,
    (TauCeti.ENNReal.limsup_coe_mul_log_mono
      (.of_forall fun i => measure_mono fun ν hν => ?_)).trans hr⟩
  · refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun δ hδ => ?_
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ≥0, 0 < R ∧ (r : ℝ≥0∞) / R ≤ δ := by
      have hlim : Tendsto (fun R : ℝ≥0 => (r : ℝ≥0∞) / R) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_div
          (ENNReal.tendsto_coe_nhds_top.2 tendsto_id) (.inr ENNReal.coe_ne_top)
      exact ((eventually_gt_atTop 0).and (hlim.eventually_le_const hδ)).exists
    obtain ⟨K, hK, hVK⟩ := hK R
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    calc (ν : Measure X) Kᶜ ≤ (ν : Measure X) {x | (R : ℝ≥0∞) ≤ V x} :=
          measure_mono fun x hx => mem_ofPred.2 (not_le.1 fun h => hx (hVK h)).le
      _ ≤ (∫⁻ x, V x ∂(ν : Measure X)) / R := meas_ge_le_lintegral_div hV.aemeasurable
          (by simpa using hR0.ne') ENNReal.coe_ne_top
      _ ≤ r / R := by gcongr; exact hν
      _ ≤ δ := hR
  · exact not_le.1 fun h => hν (subset_closure (mem_ofPred.2 h))

variable [OpensMeasurableSpace X] [OpensMeasurableSpace (ProbabilityMeasure X)]

/-- **Large deviations of random probability measures.** Let the laws `μ i` be exponentially tight
and let the scaled logarithmic moments of `ν ↦ ∫ g dν` converge to a real number `Λ g` for every
bounded continuous `g`. If `Λ` is differentiable along lines, then the large deviation principle
holds in the topology of weak convergence, with the rate `ν ↦ sup_g (∫ g dν - Λ g)`. -/
theorem hasLDP_probabilityMeasure (ht : IsExponentiallyTight l ε μ) (hε : Tendsto ε l (𝓝 0))
    (hΛ0 : Λ 0 ≤ 0) (hΛ : ∀ g : X →ᵇ ℝ, Tendsto (fun i => ((ε i : ℝ) : EReal) * ENNReal.log
      (∫⁻ ν, ENNReal.ofReal (Real.exp ((∫ x, g x ∂(ν : Measure X)) / ε i)) ∂μ i)) l
        (𝓝 (Λ g : EReal)))
    (hd : ∀ g h : X →ᵇ ℝ, DifferentiableAt ℝ (fun t : ℝ => Λ (g + t • h)) 0) :
    HasLDP l ε μ fun ν => ⨆ g : X →ᵇ ℝ, ENNReal.ofReal (∫ x, g x ∂(ν : Measure X) - Λ g) :=
  hasLDP_iSup_ofReal_sub (φ := ProbabilityMeasure.integralLinearMap) ht hε
    ProbabilityMeasure.isInducing_integral hΛ0 hΛ hd

/-- The rate function of `ProbabilityTheory.hasLDP_probabilityMeasure` is good. -/
theorem isGoodRateFunction_probabilityMeasure [l.NeBot] (ht : IsExponentiallyTight l ε μ)
    (hε : Tendsto ε l (𝓝 0)) (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ g : X →ᵇ ℝ, Tendsto (fun i => ((ε i : ℝ) : EReal) * ENNReal.log
      (∫⁻ ν, ENNReal.ofReal (Real.exp ((∫ x, g x ∂(ν : Measure X)) / ε i)) ∂μ i)) l
        (𝓝 (Λ g : EReal)))
    (hd : ∀ g h : X →ᵇ ℝ, DifferentiableAt ℝ (fun t : ℝ => Λ (g + t • h)) 0) :
    IsGoodRateFunction fun ν : ProbabilityMeasure X =>
      ⨆ g : X →ᵇ ℝ, ENNReal.ofReal (∫ x, g x ∂(ν : Measure X) - Λ g) :=
  isGoodRateFunction_iSup_ofReal_sub (φ := ProbabilityMeasure.integralLinearMap) ht hε
    ProbabilityMeasure.isInducing_integral hΛ0 hΛ hd

end ProbabilityTheory
