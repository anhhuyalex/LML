/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Vanishing events pulled back along measure-preserving maps
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- If `g k` preserves measure and the events `B k`, not necessarily measurable, have vanishing
probability, then so do their preimages. -/
theorem MeasurePreserving.tendsto_measure_preimage_zero {ι : Type*} {l : Filter ι}
    {Ω Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ω' i)]
    {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ω' i)} [∀ i, IsFiniteMeasure (ν i)]
    {g : ∀ i, Ω i → Ω' i} (hg : ∀ i, MeasurePreserving (g i) (μ i) (ν i)) {B : ∀ i, Set (Ω' i)}
    (hB : Tendsto (fun i => (ν i).real (B i)) l (𝓝 0)) :
    Tendsto (fun i => μ i (g i ⁻¹' B i)) l (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal hB
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => ?_
  refine (Measure.le_map_apply (hg i).aemeasurable _).trans_eq ?_
  rw [(hg i).map_eq, ofReal_measureReal]

end MeasureTheory
