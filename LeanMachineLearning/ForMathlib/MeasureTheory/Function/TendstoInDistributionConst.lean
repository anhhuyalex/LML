/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Convergence in distribution to a constant

Random elements `Y i` of a completely regular space, each defined on its own probability space,
converge in distribution to a deterministic point `c` if and only if every neighbourhood of `c`
has probability tending to one. No metric is needed; for a space of probability measures with the
topology of weak convergence this is the form in which "the empirical measures converge in law to
the point mass at `ν`" is proved and used.

## Main results

* `MeasureTheory.tendsto_integral_of_tendsto_measure_notMem_nhds`: the easy direction, in any
  topological space and for functions that are only continuous at the point.
* `MeasureTheory.tendsto_integral_comp_of_tendsto_integral_dist`: the same conclusion from
  convergence in mean.
* `MeasureTheory.tendsto_integral_norm_integral_sub_of_tendsto_measure_notMem_nhds`: for random
  probability measures, weak convergence in probability gives convergence in mean of the integrals.
* `MeasureTheory.tendstoInDistribution_const_iff_forall_nhds`: the equivalence.
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology BoundedContinuousFunction ENNReal

namespace MeasureTheory

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] [TopologicalSpace E] {l : Filter ι} {Y : ∀ i, Ω i → E} {c : E}

/-- If every neighbourhood of `c` has probability tending to one under the law of `Y i`, and if `f`
is continuous at `c` and eventually bounded on the values of `Y i`, then the means of `f (Y i)` tend
to `f c`. -/
theorem tendsto_integral_of_tendsto_measure_notMem_nhds {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (h : ∀ U ∈ 𝓝 c, Tendsto (fun i => P i {ω | Y i ω ∉ U}) l (𝓝 0)) {f : E → F}
    (hfc : ContinuousAt f c) (hf : ∀ i, AEStronglyMeasurable (fun ω => f (Y i ω)) (P i)) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ‖f (Y i ω)‖ ≤ C) :
    Tendsto (fun i => ∫ ω, f (Y i ω) ∂P i) l (𝓝 (f c)) := by
  refine tendsto_integral_of_tendsto_measureReal_norm_sub_ge P hf hC fun ε hε => ?_
  have hU : {y | ‖f y - f c‖ < ε} ∈ 𝓝 c := hfc.eventually (eventually_norm_sub_lt (f c) hε)
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h _ hU)
  simpa [Function.comp_def, Measure.real] using h0

/-- **Convergence in mean to a point gives convergence of the means of a function of `Y i`.** If
`𝔼 dist (Y i) c → 0`, and if `f` is continuous at `c` and eventually bounded on the values of `Y i`,
then the means of `f (Y i)` tend to `f c`. -/
theorem tendsto_integral_comp_of_tendsto_integral_dist {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Y : ∀ i, Ω i → E} {c : E}
    (hY : ∀ᶠ i in l, Integrable (fun ω => dist (Y i ω) c) (P i))
    (h : Tendsto (fun i => ∫ ω, dist (Y i ω) c ∂P i) l (𝓝 0)) {f : E → F}
    (hfc : ContinuousAt f c) (hf : ∀ i, AEStronglyMeasurable (fun ω => f (Y i ω)) (P i)) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ‖f (Y i ω)‖ ≤ C) :
    Tendsto (fun i => ∫ ω, f (Y i ω) ∂P i) l (𝓝 (f c)) := by
  refine tendsto_integral_of_tendsto_measure_notMem_nhds (fun U hU => ?_) hfc hf hC
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have h1 := ENNReal.tendsto_ofReal
    (tendsto_measureReal_le_abs_of_tendsto_integral_abs hY (by simpa only [abs_dist] using h) hε)
  simp only [ENNReal.ofReal_zero, abs_dist] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun i => ?_
  dsimp only
  rw [ofReal_measureReal]
  refine measure_mono fun ω hω => mem_ofPred_eq ▸ not_lt.1 fun hlt => hω (hεU ?_)
  exact Metric.mem_ball.2 hlt

/-- **Weak convergence in probability gives convergence in mean of the integrals.** Let `μ i` be
random probability measures, and let every weak neighbourhood of `ρ` have probability tending to one
under the law of `μ i`. Then `E ‖∫ f dμ i - ∫ f dρ‖ → 0` for every bounded continuous `f` with
values in a normed space. -/
theorem tendsto_integral_norm_integral_sub_of_tendsto_measure_notMem_nhds {X F : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopologyEither X F] {μ : ∀ i, Ω i → ProbabilityMeasure X}
    {ρ : ProbabilityMeasure X} (hμ : ∀ i, Measurable fun ω => (μ i ω : Measure X))
    (h : ∀ U ∈ 𝓝 ρ, Tendsto (fun i => P i {ω | μ i ω ∉ U}) l (𝓝 0)) (f : X →ᵇ F) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂(μ i ω : Measure X) - ∫ x, f x ∂(ρ : Measure X)‖ ∂P i) l
      (𝓝 0) := by
  have hc : Continuous fun ν : ProbabilityMeasure X =>
      ‖∫ x, f x ∂(ν : Measure X) - ∫ x, f x ∂(ρ : Measure X)‖ :=
    ((continuous_iff_continuousAt.2 fun ν =>
      ProbabilityMeasure.tendsto_integral f tendsto_id).sub continuous_const).norm
  have h1 (ν : ProbabilityMeasure X) : ‖∫ x, f x ∂(ν : Measure X)‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := (ν : Measure X))
      (ae_of_all _ f.norm_coe_le_norm)
  have h2 := tendsto_integral_of_tendsto_measure_notMem_nhds h hc.continuousAt (C := ‖f‖ + ‖f‖)
    (fun i => ((StronglyMeasurable.integral_kernel (κ := (⟨_, hμ i⟩ : Kernel (Ω i) X))
      f.continuous.stronglyMeasurable).sub stronglyMeasurable_const).norm.aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun ω => by
      simpa using (norm_sub_le _ _).trans (add_le_add (h1 (μ i ω)) (h1 ρ)))
  simpa using h2

variable [MeasurableSpace E] [OpensMeasurableSpace E] {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Convergence in distribution to a constant is convergence in probability.** Random elements
of a completely regular space, on possibly different probability spaces, converge in distribution to
the point `c` if and only if every neighbourhood of `c` has probability tending to one. -/
theorem tendstoInDistribution_const_iff_forall_nhds [CompletelyRegularSpace E]
    (hY : ∀ i, AEMeasurable (Y i) (P i)) :
    TendstoInDistribution Y l (fun _ : Ω' => c) P P' ↔
      ∀ U ∈ 𝓝 c, Tendsto (fun i => P i {ω | Y i ω ∉ U}) l (𝓝 0) := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY aemeasurable_const]
  simp only [integral_const, probReal_univ, one_smul]
  refine ⟨fun h U hU => ?_, fun h f => tendsto_integral_of_tendsto_measure_notMem_nhds h
    f.continuous.continuousAt (fun i =>
      (f.continuous.measurable.comp_aemeasurable (hY i)).aestronglyMeasurable)
        (.of_forall fun i => ae_of_all _ fun ω => f.norm_coe_le_norm (Y i ω))⟩
  obtain ⟨g, hg, hgc, hgU⟩ := CompletelyRegularSpace.completely_regular c (interior U)ᶜ
    isOpen_interior.isClosed_compl (fun hc => hc (mem_interior_iff_mem_nhds.2 hU))
  let f : E →ᵇ ℝ := .ofNormedAddCommGroup (fun y => (g y : ℝ)) (by fun_prop) 1 fun y => by
    rw [Real.norm_of_nonneg (g y).property.1]; exact (g y).property.2
  have hf (y : E) : f y = g y := rfl
  have hlim : Tendsto (fun i => ENNReal.ofReal (∫ ω, f (Y i ω) ∂P i)) l (𝓝 0) := by
    simpa [hf, hgc] using ENNReal.tendsto_ofReal (h f)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun i => ?_
  have hm : AEMeasurable (fun ω => f (Y i ω)) (P i) :=
    f.continuous.measurable.comp_aemeasurable (hY i)
  dsimp only
  rw [ofReal_integral_eq_lintegral_ofReal (.of_bound hm.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun ω => f.norm_coe_le_norm _)) (ae_of_all _ fun ω => (g (Y i ω)).property.1)]
  calc P i {ω | Y i ω ∉ U} ≤ P i {ω | 1 ≤ ENNReal.ofReal (f (Y i ω))} := measure_mono fun ω hω => by
        have : g (Y i ω) = 1 := hgU fun hmem => hω (interior_subset hmem)
        simp [hf, this]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (f (Y i ω)) ∂P i := by
        simpa using meas_ge_le_lintegral_div hm.ennreal_ofReal one_ne_zero ENNReal.one_ne_top

end MeasureTheory
