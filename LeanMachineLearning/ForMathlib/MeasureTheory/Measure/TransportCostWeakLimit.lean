/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
public import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak convergence implies convergence of the transport cost on a bounded space

For probability measures on a separable metric space whose distance is bounded, weak convergence
`μ i → ν` implies `W (μ i, ν) → 0` for the transport cost of the distance (Tau Ceti's
`TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure`). With Prokhorov's theorem this makes
every tight family of probability measures on a bounded separable space sequentially compact for the
transport cost (Talagrand's sentence before (6.222), Section 6.7).

## Main declarations

* `MeasureTheory.tendsto_transportCost_edist_of_tendsto`: weak convergence implies convergence of
  the transport cost.
* `MeasureTheory.eventually_transportCost_edist_le`: the same statement with an explicit bound.
* `MeasureTheory.exists_tendsto_transportCost_subseq`: a tight sequence has a convergent
  subsequence.
-/

@[expose] public section

open TauCeti

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y]

/-- **Weak convergence implies convergence of the transport cost** on a space with a bounded
distance (`edist ≤ D < ∞`). This is the bounded cost `edist` in Tau Ceti's
`TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure`. -/
theorem tendsto_transportCost_edist_of_tendsto {ι : Type*} {L : Filter ι} {D : ℝ≥0∞}
    (hD : ∀ x y : Y, edist x y ≤ D) (hDt : D ≠ ⊤) (μs : ι → ProbabilityMeasure Y)
    (ν : ProbabilityMeasure Y)
    (hlim : Tendsto μs L (𝓝 ν)) :
    Tendsto (fun i => transportCost (fun z : Y × Y => edist z.1 z.2) (μs i : Measure Y) ν) L
        (𝓝 0) :=
  TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure hDt (fun z => hD z.1 z.2)
    (fun ε hε => ⟨ε, hε, fun _ _ h => h.le⟩) hlim

/-- If `μ i → ν` weakly and `edist ≤ D`, then for every `x > 0` eventually
`W (μ i, ν) ≤ x (2 + 3 D)`. -/
theorem eventually_transportCost_edist_le {ι : Type*} {L : Filter ι} {D : ℝ≥0∞}
    (hD : ∀ x y : Y, edist x y ≤ D) (μs : ι → ProbabilityMeasure Y) (ν : ProbabilityMeasure Y)
    (hlim : Tendsto μs L (𝓝 ν)) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ i in L, transportCost (fun z : Y × Y => edist z.1 z.2) (μs i : Measure Y) ν ≤
      ENNReal.ofReal x * (2 + 3 * D) := by
  have hx' : ENNReal.ofReal x ≠ 0 := by simpa using hx
  by_cases hDt : D = ⊤
  · refine Eventually.of_forall fun _ => le_top.trans_eq ?_
    rw [hDt, ENNReal.mul_top (by norm_num), add_top, ENNReal.mul_top hx']
  refine ENNReal.tendsto_nhds_zero.1 (tendsto_transportCost_edist_of_tendsto hD hDt μs ν hlim) _
    (ENNReal.mul_pos hx' ?_)
  exact (lt_of_lt_of_le (by norm_num) le_self_add).ne'

variable [BorelSpace Y]

/-- **Tight families are sequentially compact for the transport cost** (on a space with a bounded
distance): a sequence of probability measures such that for every `ε` one compact set carries all
but `ε` of the mass of every term has a subsequence converging weakly, and for the transport cost
of the distance, to a probability measure. -/
theorem exists_tendsto_transportCost_subseq {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D)
    (hDt : D ≠ ⊤) (μ : ℕ → ProbabilityMeasure Y)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ n, (μ n : Measure Y) Kᶜ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure Y), StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧
      Tendsto (fun k => transportCost (fun z : Y × Y => edist z.1 z.2) (μ
          (φ k) : Measure Y) ν) atTop
        (𝓝 0) := by
  have htight' : IsTightMeasureSet {((ν : ProbabilityMeasure Y) : Measure Y) | ν ∈ range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, h⟩ := htight ε hε
    exact ⟨K, hK, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact h n⟩
  obtain ⟨ν, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight').tendsto_subseq
    fun n => subset_closure ⟨n, rfl⟩
  exact ⟨φ, ν, hφ, hlim, tendsto_transportCost_edist_of_tendsto hD hDt (μ ∘ φ) ν hlim⟩

end MeasureTheory
