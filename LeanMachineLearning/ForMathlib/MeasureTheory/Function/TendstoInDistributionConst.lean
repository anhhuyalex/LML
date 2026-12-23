/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Convergence in distribution to a constant

Random elements `Y i` of a completely regular space, each defined on its own probability space,
converge in distribution to a deterministic point `c` if and only if every neighbourhood of `c`
has probability tending to one. No metric is needed; for a space of probability measures with the
topology of weak convergence this is the form in which "the empirical measures converge in law to
the point mass at `ν`" is proved and used.

## Main results

* `MeasureTheory.tendsto_integral_of_tendsto_measure_notMem_nhds`: the easy direction, in any
  topological space.
* `MeasureTheory.tendstoInDistribution_const_iff`: the equivalence.
-/

public section

open Filter Set
open scoped Topology BoundedContinuousFunction ENNReal

namespace MeasureTheory

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] [TopologicalSpace E] {l : Filter ι} {Y : ∀ i, Ω i → E} {c : E}

/-- If every neighbourhood of `c` has probability tending to one under the law of `Y i`, then the
means of a bounded continuous function of `Y i` tend to its value at `c`. -/
theorem tendsto_integral_of_tendsto_measure_notMem_nhds
    (h : ∀ U ∈ 𝓝 c, Tendsto (fun i => P i {ω | Y i ω ∉ U}) l (𝓝 0)) (f : E →ᵇ ℝ)
    (hf : ∀ i, AEStronglyMeasurable (fun ω => f (Y i ω)) (P i)) :
    Tendsto (fun i => ∫ ω, f (Y i ω) ∂P i) l (𝓝 (f c)) := by
  refine tendsto_integral_of_tendsto_measureReal_norm_sub_ge P hf
    (Eventually.of_forall fun i => ae_of_all _ fun ω => f.norm_coe_le_norm (Y i ω)) fun ε hε => ?_
  have hU : {y | ‖f y - f c‖ < ε} ∈ 𝓝 c :=
    f.continuous.continuousAt.eventually (eventually_norm_sub_lt (f c) hε)
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h _ hU)
  simpa [Function.comp_def, Measure.real] using h0

variable [MeasurableSpace E] [OpensMeasurableSpace E] {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Convergence in distribution to a constant is convergence in probability.** Random elements
of a completely regular space, on possibly different probability spaces, converge in distribution to
the point `c` if and only if every neighbourhood of `c` has probability tending to one. -/
theorem tendstoInDistribution_const_iff [CompletelyRegularSpace E]
    (hY : ∀ i, AEMeasurable (Y i) (P i)) :
    TendstoInDistribution Y l (fun _ : Ω' => c) P P' ↔
      ∀ U ∈ 𝓝 c, Tendsto (fun i => P i {ω | Y i ω ∉ U}) l (𝓝 0) := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY aemeasurable_const]
  simp only [integral_const, probReal_univ, one_smul]
  refine ⟨fun h U hU => ?_, fun h f => tendsto_integral_of_tendsto_measure_notMem_nhds h f fun i =>
    (f.continuous.measurable.comp_aemeasurable (hY i)).aestronglyMeasurable⟩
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
