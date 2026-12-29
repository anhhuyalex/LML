/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.ConditionalChaos
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKMagnetizationChaos
import LeanMachineLearning.SpinGlasses.Talagrand.SpinDecorrelation.SKAsymptoticProduct
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.KacChaos
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import LeanMachineLearning.SpinGlasses.Talagrand.SpinDecorrelation.SpinDecorrelation
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinGaussian
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The spins of the SK model are chaotic under the averaged Gibbs measure

For `4 β² < 1` the spins of the SK model, drawn from the Gibbs measure of a random disorder, form a
chaotic system in the sense of Kac: any `m` spins are asymptotically independent, and each has the
law on `{-1, 1}` with mean `E tanh (β √q z + h)`.

The proof combines two facts. For most disorders any `m` spins are almost independent under the
Gibbs measure, with means `⟨σ_i⟩`. And these means are themselves chaotic under the disorder.

## Main statements

* `SpinGlasses.isKacChaotic_spin`: the spins are chaotic under the averaged Gibbs measure.

## Implementation notes

For a fixed disorder the statement is different. The spins are then almost independent, but with
different means `⟨σ_i⟩`, so their joint law is not close to a power of one law.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, Sections 1.4 and 1.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace SpinGlasses

/-- The Gibbs measure of the SK model depends measurably on the disorder. -/
theorem measurable_tilted_skGibbsEnergy (N : ℕ) (β h : ℝ) :
    Measurable fun g => (Measure.count : Measure (Fin N → ℤˣ)).tilted (skGibbsEnergy N β h g) :=
  Measure.measurable_tilted _
    (measurable_from_prod_countable_left fun σ => measurable_skGibbsEnergy N β h σ)

/-- The averaged Gibbs measure of the SK model is a probability measure. -/
instance isProbabilityMeasure_bind_skGibbsEnergy (N : ℕ) (β h : ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).bind fun g =>
      (Measure.count : Measure (Fin N → ℤˣ)).tilted (skGibbsEnergy N β h g)) :=
  isProbabilityMeasure_bind (measurable_tilted_skGibbsEnergy N β h).aemeasurable
    (.of_forall fun _ => isProbabilityMeasure_tilted .of_finite)

/-- On average over the disorder, the joint law of `m` spins under the Gibbs measure is close to the
product of their laws. -/
theorem integral_abs_integral_spins_sub_le {N m : ℕ} (hN : 0 < N) {β h q : ℝ}
    (hβ : 4 * β ^ 2 < 1)
    (hq : ∫ x : ℝ, Real.tanh (β * √q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (F : (Fin m → ℤˣ) →ᵇ ℝ) (e : Fin m ↪ Fin N) :
    ∫ g, |∫ σ : Fin N → ℤˣ, F (fun j => σ (e j)) ∂(Measure.count.tilted (skGibbsEnergy N β h g)) -
        ∫ y, F y ∂(Measure.pi fun j => spinLaw[∫ σ : Fin N → ℤˣ, ((σ (e j) : ℤ) : ℝ)
          ∂(Measure.count.tilted (skGibbsEnergy N β h g))])|
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      ‖F‖ * √(4 ^ m * spinDecorrConst m *
        (((√(1 / 2 - 2 * β ^ 2))⁻¹ - 1) / ((1 / 4 - β ^ 2) * N))) := by
  have hTV := sk_gibbs_marginal_totalVariation_le hN β h q hq (by linarith) e e.injective
  simp only [← skGibbsEnergy_def] at hTV
  set P := Measure.pi fun _ : FinPairs N => gaussianReal 0 1
  let D (g : FinPairs N → ℝ) : ℝ := ∑ η : Fin m → ℤˣ,
    |(Measure.count.tilted (skGibbsEnergy N β h g)).real {σ : Fin N → ℤˣ | ∀ i, σ (e i) = η i} -
      ∏ i, (1 + ((η i : ℤ) : ℝ) * ∫ σ : Fin N → ℤˣ, ((σ (e i) : ℤ) : ℝ)
        ∂(Measure.count.tilted (skGibbsEnergy N β h g))) / 2|
  have hpt (g : FinPairs N → ℝ) :
      |∫ σ : Fin N → ℤˣ, F (fun j => σ (e j)) ∂(Measure.count.tilted (skGibbsEnergy N β h g)) -
        ∫ y, F y ∂(Measure.pi fun j => spinLaw[∫ σ : Fin N → ℤˣ, ((σ (e j) : ℤ) : ℝ)
          ∂(Measure.count.tilted (skGibbsEnergy N β h g))])| ≤ ‖F‖ * D g := by
    have hG : IsProbabilityMeasure (Measure.count.tilted (skGibbsEnergy N β h g)) :=
      isProbabilityMeasure_tilted .of_finite
    exact abs_integral_sub_integral_pi_spinLaw_le _ (fun j => measurable_pi_apply (e j))
      F.norm_coe_le_norm
  have hDm : Measurable D := by
    refine Finset.measurable_sum _ fun η _ => continuous_abs.measurable.comp (.sub ?_ ?_)
    · exact ((Measure.measurable_coe (Set.toFinite _).measurableSet).comp
        (measurable_tilted_skGibbsEnergy N β h)).ennreal_toReal
    · have := fun i => measurable_integral_spin_skGibbsEnergy N β h (e i)
      fun_prop
  have hD0 (g : FinPairs N → ℝ) : 0 ≤ D g := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDC (g : FinPairs N → ℝ) : ‖D g‖ ≤ ∑ _η : Fin m → ℤˣ, (1 + 1) := by
    rw [Real.norm_of_nonneg (hD0 g)]
    refine Finset.sum_le_sum fun η _ => (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have hG : IsProbabilityMeasure (Measure.count.tilted (skGibbsEnergy N β h g)) :=
        isProbabilityMeasure_tilted .of_finite
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      have h1 := abs_le.1 (abs_integral_spin_le_one (skGibbsEnergy N β h g) (e i))
      rw [abs_le]
      rcases Int.units_eq_one_or (η i) with h | h <;> simp only [h] <;> push_cast <;>
        constructor <;> linarith
  have hD2 : Integrable (fun g => D g ^ 2) P :=
    .of_bound (hDm.pow_const 2).aestronglyMeasurable _
      (.of_forall fun g => (norm_pow (D g) 2).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hDC g) 2))
  obtain ⟨hDi, hDle⟩ := integrable_and_integral_abs_le_sqrt hDm.aestronglyMeasurable hD2 hTV
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hDi.const_mul ‖F‖)
    (.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  simp only [abs_of_nonneg (hD0 _)] at hDle
  gcongr

/-- **The spins of the SK model are chaotic under the averaged Gibbs measure.** Let `4 β² < 1`
and let `q` solve the replica-symmetric equation. Draw the disorder, and then the `N` spins from the
Gibbs measure. As `N` tends to infinity, the joint law of any `m` spins converges to the law of `m`
independent spins with mean `E tanh (β √q z + h)`, where `z` is standard Gaussian. -/
theorem isKacChaotic_spin {β : ℝ} (hβ : 4 * β ^ 2 < 1) {h q : ℝ}
    (hq : ∫ x : ℝ, Real.tanh (β * √q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    {ν : ProbabilityMeasure ℤˣ} (hν : ∫ s, ((s : ℤ) : ℝ) ∂(ν : Measure ℤˣ) =
      ∫ x, Real.tanh (β * √q * x + h) ∂(gaussianReal 0 1)) :
    IsKacChaotic (fun N => (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).bind fun g =>
        (Measure.count : Measure (Fin N → ℤˣ)).tilted (skGibbsEnergy N β h g))
      (fun N (i : Fin N) σ => σ i) atTop ν := by
  obtain ⟨K, hKc, hK⟩ := exists_continuous_eq_spinLaw
  let G (N : ℕ) : Kernel (FinPairs N → ℝ) (Fin N → ℤˣ) :=
    ⟨fun g => Measure.count.tilted (skGibbsEnergy N β h g), measurable_tilted_skGibbsEnergy N β h⟩
  have (N : ℕ) : IsMarkovKernel (G N) := ⟨fun g => isProbabilityMeasure_tilted .of_finite⟩
  have hKm : Measurable fun t => (K t : Measure ℤˣ) :=
    measurable_subtypeVal.comp hKc.measurable_probabilityMeasure
  refine isKacChaotic_of_conditional (G := G) (isKacChaotic_integral_spin hβ hq) hKc
    (fun N i => measurable_pi_apply i) (fun m F => ?_) ?_
  · set c := 4 ^ m * spinDecorrConst m * (((√(1 / 2 - 2 * β ^ 2))⁻¹ - 1) / (1 / 4 - β ^ 2))
    have hlim : Tendsto (fun N : ℕ => ‖F‖ * √(c / N)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat c).sqrt).const_mul ‖F‖
    refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
      (hlim.comp tendsto_comap)
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with p hp
    simp only [hK _ (abs_integral_spin_le_one _ _), G, Kernel.coe_mk]
    refine (integral_abs_integral_spins_sub_le hp hβ hq F p.2).trans_eq ?_
    simp only [c, Function.comp_apply, div_div, mul_div_assoc]
  · have ht : Measurable fun x => Real.tanh (β * √q * x + h) := by fun_prop
    have := isProbabilityMeasure_bind (m := (((gaussianReal 0 1).toProbabilityMeasure.map
      fun x => Real.tanh (β * √q * x + h)) : Measure ℝ)) hKm.aemeasurable
      (.of_forall fun t => inferInstance)
    refine (eq_spinLaw_integral _).trans (.trans (congrArg (fun x => spinLaw[x]) ?_)
      (eq_spinLaw_integral _).symm)
    rw [hν, Measure.integral_bind hKm.aemeasurable .of_finite, ProbabilityMeasure.toMeasure_map,
      integral_map ht.aemeasurable]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      have hx := (Real.abs_tanh_lt_one (β * √q * x + h)).le
      simp only [hK _ hx, integral_spinLaw hx]
      push_cast
      ring
    · exact (Measurable.of_discrete.stronglyMeasurable.integral_kernel
        (κ := ⟨fun t => (K t : Measure ℤˣ), hKm⟩)).aestronglyMeasurable

end SpinGlasses
