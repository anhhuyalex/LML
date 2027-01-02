/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Measure.Continuity
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Events which almost every sequence of samples eventually belongs to

If almost every point belongs to `S i` for all large `i`, then the measure of `S i` tends to the
total mass: this is `MeasureTheory.tendsto_measure_of_ae_eventually_mem` of Tau Ceti. Here is the
version for events that depend on finitely many independent samples.

## Main results

* `MeasureTheory.tendsto_pi_measure_of_ae_eventually_mem`: the version for independent samples,
  where the `k`-th set depends on the first `N k` samples of an infinite sequence.
-/

open Filter Set
open scoped Topology

public section

namespace MeasureTheory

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
