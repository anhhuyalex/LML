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
(`MeasureTheory.mapClusterPt_of_tendsto_empiricalMeasure`, a local form of Tau Ceti's
`TauCeti.Probability.denseRange_of_tendsto_empiricalMeasure`); hence an i.i.d. sample is almost
surely dense in the support of its law (`ProbabilityTheory.ae_forall_mapClusterPt_of_mem_support`).

## Main declarations

* `ProbabilityTheory.ae_tendsto_empiricalMeasure`: Varadarajan's theorem for i.i.d. coordinates.
* `MeasureTheory.mapClusterPt_of_tendsto_empiricalMeasure`: support points are cluster points.
* `ProbabilityTheory.ae_forall_mapClusterPt_of_mem_support`: the almost sure form.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

namespace MeasureTheory

/-- If the empirical measures `(n + 1)⁻¹ ∑_{i ≤ n} δ_{x i}` of a sequence converge weakly to `ν`,
then every point of the support of `ν` is a cluster point of the sequence. -/
theorem mapClusterPt_of_tendsto_empiricalMeasure [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {x : ℕ → X} {ν : Measure X} [IsProbabilityMeasure ν]
    (hx : Tendsto (TauCeti.Probability.empiricalMeasure x) atTop (𝓝 ν.toProbabilityMeasure))
    {p : X} (hp : p ∈ ν.support) : MapClusterPt p atTop x := by
  rw [mapClusterPt_iff_frequently]
  intro U hU
  by_contra hfreq
  rw [not_frequently] at hfreq
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfreq
  have hpos : 0 < ν (interior U) :=
    (ν.mem_support_iff_forall p).1 hp _ (interior_mem_nhds.2 hU)
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx (isOpen_interior (s := U))
  have hmeas : MeasurableSet (interior U) := isOpen_interior.measurableSet
  have hbound : ∀ n : ℕ, (TauCeti.Probability.empiricalMeasure x n : Measure X) (interior U) ≤
      (N : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    rw [empiricalMeasure_apply hmeas, mul_comm]
    refine mul_le_mul_left ?_ _
    calc ∑ i ∈ range (n + 1), (interior U).indicator (1 : X → ℝ≥0∞) (x i)
        ≤ ∑ i ∈ range N, (interior U).indicator (1 : X → ℝ≥0∞) (x i) :=
          sum_le_sum_of_ne_zero fun i _ hi => by
            rw [Finset.mem_range]
            by_contra hiN
            exact hi (indicator_of_notMem (fun hmem => hN i (not_lt.1 hiN)
              (interior_subset hmem)) _)
      _ ≤ ∑ i ∈ range N, (1 : ℝ≥0∞) := sum_le_sum fun i _ => by
          by_cases h : x i ∈ interior U <;> simp [h]
      _ = N := by simp
  have hzero : Tendsto (fun n : ℕ =>
      (TauCeti.Probability.empiricalMeasure x n : Measure X) (interior U)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le)
      hbound
    have h0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.natCast_ne_top N))
  rw [hzero.liminf_eq] at hle
  exact hpos.ne' (le_antisymm hle zero_le)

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
  exact mapClusterPt_of_tendsto_empiricalMeasure hx hp

end ProbabilityTheory
