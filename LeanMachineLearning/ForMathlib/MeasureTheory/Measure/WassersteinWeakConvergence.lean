/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Convergence in the Wasserstein distance implies weak convergence

If the `p`-Wasserstein distance of probability measures `μ i` to a probability measure `ν` tends
to zero, for some `p ≥ 1`, then `μ i → ν` weakly. No moment is assumed to be finite. Tau Ceti
proves this for its spaces of measures with finite moments, as the continuity of the inclusion in
the space of probability measures; the proof here uses its bound for the Lévy–Prokhorov distance.

## Main results

* `MeasureTheory.tendsto_probabilityMeasure_of_tendsto_wassersteinEDist`.
-/

public section

open Filter TauCeti
open scoped Topology ENNReal

namespace MeasureTheory

variable {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {l : Filter ι} {μ : ι → ProbabilityMeasure X}
  {ν : ProbabilityMeasure X} {p : ℝ≥0∞}

/-- **Convergence in a Wasserstein distance `W_p`, `p ≥ 1`, implies weak convergence.** -/
theorem tendsto_probabilityMeasure_of_tendsto_wassersteinEDist (hp : 1 ≤ p)
    (h : Tendsto (fun i ↦ wassersteinEDist p (μ i : Measure X) ν) l (𝓝 0)) :
    Tendsto μ l (𝓝 ν) := by
  suffices h' : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μ i)) l
      (𝓝 (LevyProkhorov.ofMeasure ν)) from
    (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp h'
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  filter_upwards [h.eventually_lt_const (ENNReal.mul_pos hε2.ne' hε2.ne')] with i hi
  have hLP := levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist hp hi
  rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP).trans_lt ?_
  rw [ENNReal.toReal_ofReal (half_pos hε).le]
  exact half_lt_self hε

end MeasureTheory
