/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
public import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Weak convergence of empirical measures (Varadarajan)

For an i.i.d. sequence `x` with law `ν` on a second countable space, the empirical measures
`TauCeti.Probability.empiricalMeasure x n = (n + 1)⁻¹ ∑_{i ≤ n} δ_{x i}` converge weakly to `ν`
almost surely (`ProbabilityTheory.ae_tendsto_empiricalMeasure`). This is the i.i.d. case of Tau
Ceti's theorem for conditionally i.i.d. processes,
`TauCeti.Probability.ConditionallyIIDWith.tendsto_empiricalMeasure_ae`.

As a deterministic consequence, if the empirical measures of a sequence converge weakly to `ν`,
then every point of the support of `ν` is a cluster point of the sequence
(Tau Ceti's `Filter.Tendsto.mapClusterPt_of_empiricalMeasure`); hence an i.i.d. sample is almost
surely dense in the support of its law (`ProbabilityTheory.ae_forall_mapClusterPt_of_mem_support`).

## Main declarations

* `ProbabilityTheory.ae_tendsto_empiricalMeasure`: Varadarajan's theorem for i.i.d. coordinates.
* `ProbabilityTheory.ae_forall_mapClusterPt_of_mem_support`: the almost sure form.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

namespace MeasureTheory

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- **Varadarajan's theorem.** The empirical measures `(n + 1)⁻¹ ∑_{i ≤ n} δ_{x i}` of an i.i.d.
sequence with law `ν` on a second-countable space converge weakly to `ν` almost surely. This is
the case of independent coordinates of Tau Ceti's
`TauCeti.Probability.ConditionallyIIDWith.tendsto_empiricalMeasure_ae`. -/
theorem ae_tendsto_empiricalMeasure [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (TauCeti.Probability.empiricalMeasure x) atTop (𝓝 ν.toProbabilityMeasure) := by
  have h : ConditionallyIIDWith (Measure.infinitePi fun _ : ℕ => ν) (fun i x => x i)
      fun _ => ν.toProbabilityMeasure :=
    conditionallyIIDWith_const_iff_iIndepFun_and_map_eq.2
      ⟨fun i => (measurable_pi_apply i).aemeasurable,
        iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id,
        fun i => by simp [Measure.infinitePi_map_eval]⟩
  exact h.tendsto_empiricalMeasure_ae

/-- **An i.i.d. sample is dense in the support of its law:** almost surely, every point of the
support of `ν` is a cluster point of the sequence, i.e. is approached by infinitely many terms. -/
theorem ae_forall_mapClusterPt_of_mem_support [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => ν), ∀ p ∈ ν.support, MapClusterPt p atTop x := by
  filter_upwards [ae_tendsto_empiricalMeasure ν] with x hx p hp
  exact hx.mapClusterPt_of_empiricalMeasure hp

end ProbabilityTheory
