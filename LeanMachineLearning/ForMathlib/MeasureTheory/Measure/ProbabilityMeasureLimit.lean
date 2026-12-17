/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Subsequential weak limits of probability measures on a compact set

On a separable metrizable space, a sequence of probability measures that all give mass `1` to a
fixed compact set `K` has a weakly convergent subsequence whose limit still gives mass `1` to `K`
(`ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one`).  The proof is Prokhorov's theorem,
in the form that the probability measures concentrated on `K` form a compact set.

A continuous map `T` that fixes every `μ n` also fixes the limit
(`ProbabilityMeasure.map_eq_of_tendsto`): symmetries pass to weak limits.
-/

@[expose] public section

open Filter Topology TopologicalSpace Set

namespace MeasureTheory.ProbabilityMeasure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetrizableSpace E] [SeparableSpace E] [T2Space E]

/-- **Prokhorov, sequential form.**  A sequence of probability measures on a separable metrizable
space, all concentrated on a compact set `K`, has a weakly convergent subsequence, and the limit is
concentrated on `K`. -/
theorem exists_tendsto_subseq_of_measure_eq_one {K : Set E} (hK : IsCompact K)
    (μ : ℕ → ProbabilityMeasure E) (hμ : ∀ n, (μ n : Measure E) K = 1) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure E), StrictMono φ ∧ (ν : Measure E) K = 1 ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hc (ρ : ProbabilityMeasure E) : ρ Kᶜ ≤ 0 ↔ (ρ : Measure E) K = 1 := by
    rw [nonpos_iff_eq_zero, null_iff_toMeasure_null,
      prob_compl_eq_zero_iff hK.isClosed.measurableSet]
  obtain ⟨ν, hν, φ, hφ, h⟩ := (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) tendsto_const_nhds (fun _ => hK) (.inr monotone_const)).tendsto_subseq
      (x := μ) fun n _ => (hc _).2 (hμ n)
  exact ⟨φ, ν, hφ, (hc ν).1 (hν 0), h⟩

omit [SeparableSpace E] [T2Space E] in
/-- **Symmetries pass to weak limits:** if a continuous map `T` fixes `μ n` eventually and `μ n → ν`
weakly, then `T` fixes `ν`. -/
theorem map_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} {T : E → E} (hT : Continuous T) (hinv : ∀ᶠ n in l, (μ n).map T = μ n)
    (hlim : Tendsto μ l (𝓝 ν)) : ν.map T = ν :=
  tendsto_nhds_unique ((tendsto_map_of_tendsto_of_continuous μ ν hlim hT).congr' hinv) hlim

end MeasureTheory.ProbabilityMeasure
