/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.KacChaos
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLocalMagnetizations
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinGaussian
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The local magnetizations of the SK model are chaotic

For `4 β² < 1` the Gibbs means `⟨σ_i⟩`, `i < N`, of the spins of the SK model form a system of `N`
exchangeable random variables, whose randomness is the disorder. This file restates the theorem on
the asymptotic independence of the local magnetizations as propagation of chaos in the sense of
Kac: the limit law is the law of `tanh (β √q z + h)`, for a standard Gaussian variable `z` and the
fixed point `q`.

## Main statements

* `SpinGlasses.exchangeableFamily_integral_spin`: the local magnetizations are exchangeable.
* `SpinGlasses.isKacChaotic_integral_spin`: they are chaotic.
* `SpinGlasses.tendsto_measure_empiricalMeasure_integral_spin_notMem_nhds`: for most disorders the
  empirical measure of the local magnetizations is close to the limit law.

## Implementation notes

The statements concern the law of the magnetizations under the disorder. They do not concern the
Gibbs measure for a fixed disorder: its spins are not exchangeable, and its marginals are close to
products of measures with the different means `⟨σ_i⟩`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, Section 1.7, Theorem 1.7.1.
* L.-P. Chaintron and A. Diez, *Propagation of chaos: a review of models, methods and applications.
  I*, arXiv:2203.00446, Definition 3.18 and Lemma 3.19.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Topology ENNReal

namespace SpinGlasses

/-- The Gibbs means of the spins of the SK model are exchangeable under the disorder. -/
theorem exchangeableFamily_integral_spin (N : ℕ) (β h : ℝ) :
    ExchangeableFamily (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) fun (i : Fin N) g =>
      ∫ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)) := by
  have hm := measurable_integral_spin_skGibbsEnergy N β h
  refine exchangeableFamily_of_forall_perm (fun i => (hm i).aemeasurable) fun π => ?_
  obtain ⟨φ, hφ, hφm⟩ := exists_sk_site_exchange N β h π.symm
  simp only [Equiv.symm_symm] at hφm
  simp only [← hφm]
  conv_rhs => rw [← hφ.map_eq]
  rw [Measure.map_map (by fun_prop) hφ.measurable]
  rfl

/-- **The local magnetizations of the SK model are chaotic.** For `4 β² < 1` and a solution `q` of
the replica-symmetric equation, the joint law under the disorder of the Gibbs means of any `m` spins
converges, as the number of spins tends to infinity, to the law of `m` independent copies of
`tanh (β √q z + h)`, with `z` standard Gaussian. -/
theorem isKacChaotic_integral_spin {β : ℝ} (hβ : 4 * β ^ 2 < 1) {h q : ℝ}
    (hq : ∫ x : ℝ, Real.tanh (β * √q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    IsKacChaotic (fun N => Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
      (fun N (i : Fin N) g =>
        ∫ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)))
      atTop ((gaussianReal 0 1).toProbabilityMeasure.map fun x => Real.tanh (β * √q * x + h)) := by
  have hm := fun N => measurable_integral_spin_skGibbsEnergy N β h
  have ht : Measurable fun x => Real.tanh (β * √q * x + h) := by fun_prop
  refine isKacChaotic_of_coupling (fun N i => (hm N i).aemeasurable)
    (fun N => exchangeableFamily_integral_spin N β h) fun m ε hε => ?_
  obtain ⟨K, -, hK⟩ := sk_local_magnetizations_uniform |β| (by rwa [sq_abs]) h m
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.1 hδε.1
  filter_upwards [eventually_gt_atTop m,
    (tendsto_const_div_atTop_nhds_zero_nat K).eventually_lt_const
      (show 0 < δ ^ 3 by positivity)] with N hN hKN
  obtain ⟨z, hz, hzl, hzK⟩ := hK β le_rfl q hq N hN (Fin.castLEEmb hN.le)
  refine ⟨Fin.castLEEmb hN.le, fun g i => Real.tanh (β * √q * z g i + h), by fun_prop, ?_,
    fun j => ?_⟩
  · have := Measure.pi_map_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      fun _ => ht.aemeasurable
    rw [← hzl, Measure.map_map (by fun_prop) hz] at this
    exact this
  have hb : ∀ g, ‖dist (∫ σ : Fin N → ℤˣ, ((σ (Fin.castLE hN.le j) : ℤ) : ℝ)
      ∂(Measure.count.tilted (skGibbsEnergy N β h g))) (Real.tanh (β * √q * z g j + h)) ^ 2‖ ≤
      2 ^ 2 := fun g => by
    rw [norm_pow, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    gcongr
    exact (norm_sub_le_of_le (abs_integral_spin_le_one _ _)
      (Real.abs_tanh_lt_one _).le).trans (by norm_num)
  refine (measure_mono fun g hg => hδε.2.le.trans hg).trans <|
    (measure_ofReal_le_edist_le (p := 2) hδ0 (.of_bound ?_ _ (.of_forall hb)) ?_).trans hδε.2.le
  · exact (((hm N _).dist (by fun_prop)).pow_const 2).aestronglyMeasurable
  · simp_rw [Real.dist_eq, sq_abs]
    exact ((Finset.single_le_sum (fun i _ => integral_nonneg fun g => sq_nonneg _)
      (Finset.mem_univ j)).trans hzK).trans hKN.le

/-- **The empirical measure of the local magnetizations.** For `4 β² < 1` and a solution `q` of the
replica-symmetric equation, every neighbourhood of the law of `tanh (β √q z + h)`, with `z` standard
Gaussian, contains the empirical measure of the Gibbs means of the spins with a probability which
tends to one. -/
theorem tendsto_measure_empiricalMeasure_integral_spin_notMem_nhds {β : ℝ}
    (hβ : 4 * β ^ 2 < 1) {h q : ℝ}
    (hq : ∫ x : ℝ, Real.tanh (β * √q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    {U : Set (ProbabilityMeasure ℝ)}
    (hU : U ∈ 𝓝 ((gaussianReal 0 1).toProbabilityMeasure.map
      fun x => Real.tanh (β * √q * x + h))) :
    Tendsto (fun N => (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      {g | empiricalMeasureOfFintype (fun i : Fin (N + 1) => ∫ σ : Fin (N + 1) → ℤˣ,
        ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) ∉ U})
      atTop (𝓝 0) := by
  have hm := fun N => measurable_integral_spin_skGibbsEnergy N β h
  refine tendsto_measure_empiricalMeasure_notMem_nhds_of_pair (κ := fun N => Fin (N + 1))
    (fun N i => (hm (N + 1) i).aemeasurable)
    (by simpa using tendsto_add_atTop_nat 1) ?_ U hU
  have hshift : Tendsto (fun p : Σ N, Fin 2 ↪ Fin (N + 1) =>
      (⟨p.1 + 1, p.2⟩ : Σ N, Fin 2 ↪ Fin N)) (comap Sigma.fst atTop) (comap Sigma.fst atTop) :=
    tendsto_comap_iff.2 ((tendsto_add_atTop_nat 1).comp tendsto_comap)
  exact (isKacChaotic_integral_spin hβ hq 2).comp_tendsto hshift

end SpinGlasses
