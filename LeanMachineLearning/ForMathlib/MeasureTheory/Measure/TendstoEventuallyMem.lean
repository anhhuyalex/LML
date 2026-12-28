/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Measures of sets which almost every point eventually belongs to

If almost every point belongs to `S i` for all large `i`, then the measure of `S i` tends to the
total mass, along any countably generated filter. No measurability of the sets is needed. For
measurable sets and finite measures this is a special case of
`MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure`.

## Main results

* `MeasureTheory.tendsto_measure_of_ae_eventually_mem`
* `MeasureTheory.tendsto_pi_measure_of_ae_eventually_mem`: the version for independent samples,
  where the `k`-th set depends on the first `N k` samples of an infinite sequence.
-/

open Filter Set
open scoped Topology

public section

namespace MeasureTheory

/-- If almost every point eventually belongs to `S i`, then the measure of `S i` tends to the
total mass. The sets need not be measurable. -/
theorem tendsto_measure_of_ae_eventually_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {S : ι → Set α}
    (h : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ S i) : Tendsto (fun i => μ (S i)) l (𝓝 (μ univ)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc =>
    Eventually.of_forall fun i => (measure_mono (subset_univ _)).trans_lt hc⟩
  obtain ⟨V, hV⟩ := l.exists_antitone_basis
  set T : ℕ → Set α := fun N => ⋂ i ∈ V N, S i
  have hT : Monotone T := fun a b hab => biInter_subset_biInter_left (hV.antitone hab)
  have hfull : μ (⋃ N, T N) = μ univ := by
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [h] with x hx
    obtain ⟨N, -, hN⟩ := hV.toHasBasis.eventually_iff.1 hx
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun i hi => hN hi⟩
  rw [← hfull, hT.measure_iUnion] at hc
  obtain ⟨N, hN⟩ := lt_iSup_iff.1 hc
  exact mem_of_superset (hV.toHasBasis.mem_of_mem trivial) fun i hi =>
    hN.trans_le (measure_mono (biInter_subset_of_mem hi))

/-- If, for almost every sequence of independent samples of `ν`, the first `N k` samples
eventually belong to `A k`, then the probability of `A k` tends to `1`. The sets need not be
measurable. -/
theorem tendsto_pi_measure_of_ae_eventually_mem {X κ : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {l : Filter κ} [l.IsCountablyGenerated] {N : κ → ℕ}
    {A : ∀ k, Set (Fin (N k) → X)}
    (h : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => ν, ∀ᶠ k in l, (fun i : Fin (N k) => ω i) ∈ A k) :
    Tendsto (fun k => Measure.pi (fun _ : Fin (N k) => ν) (A k)) l (𝓝 1) := by
  set P := Measure.infinitePi fun _ : ℕ => ν
  have hP : Tendsto (fun k => P ((fun (ω : ℕ → X) (i : Fin (N k)) => ω i) ⁻¹' A k)) l
      (𝓝 (P univ)) := tendsto_measure_of_ae_eventually_mem h
  rw [measure_univ] at hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hP tendsto_const_nhds (fun k => ?_)
    (fun k => prob_le_one)
  have hr : MeasurePreserving (fun (ω : ℕ → X) (i : Fin (N k)) => ω i) P
      (Measure.pi fun _ => ν) :=
    TauCeti.measurePreserving_infinitePi_pi_comp_of_injective (fun _ => ν) Fin.val_injective
  rw [← hr.map_eq]
  exact Measure.le_map_apply hr.aemeasurable _

end MeasureTheory

end
