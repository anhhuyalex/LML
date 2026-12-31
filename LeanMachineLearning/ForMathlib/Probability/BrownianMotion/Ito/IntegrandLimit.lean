/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Integrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSummableIncrements
import TauCeti.Probability.BrownianMotion.Integral.Stopping
import TauCeti.Probability.Process.Predictable.SummableIncrements
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Limits of integrands along paths

Let `K n` be predictable processes such that, along almost every path, the `L²` norms on `(0, T]` of
the consecutive differences are summable. Then the processes converge along almost every path, in
`L²` of the time, to a predictable process, which can be integrated against Brownian motion. No
moment of the differences has to be finite. The limit is predictable because it is the pointwise
limit off the predictable set where the series of differences diverges.

## Main results

* `TauCeti.exists_locallyBrownianIntegrable_tendsto`: the limit integrand.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11 (a),
  where the result is used.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- **Limits of integrands.** If the paths of the predictable processes `K n` are square integrable
on `(0, T]` and the `L²` norms of the consecutive differences are summable, then `K n` converges
along almost every path to a predictable process. -/
theorem exists_locallyBrownianIntegrable_tendsto {K : ℕ → ℝ≥0 → Ω → ℝ}
    (hK : ∀ n, IsStronglyPredictable ℱ (K n))
    (hK2 : ∀ᵐ ω ∂P, ∀ n, MemLp (K n · ω) 2 (Probability.timeMeasure T))
    (h : ∀ᵐ ω ∂P, ∑' n, eLpNorm ((K (n + 1) · ω) - (K n · ω)) 2 (Probability.timeMeasure T) ≠ ∞) :
    ∃ H, LocallyBrownianIntegrable ℱ P H ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ eLpNorm ((K n · ω) - (H · ω)) 2 (Probability.timeMeasure T)) atTop
        (𝓝 0) := by
  obtain ⟨V, -, hV, -, hlim, -⟩ := IsStronglyPredictable.exists_tendsto_indicator_and_norm_le hK
  have hKV : ∀ᵐ ω ∂P, Tendsto (fun n ↦ eLpNorm ((K n · ω) - (V · ω)) 2
      (Probability.timeMeasure T)) atTop (𝓝 0) := by
    filter_upwards [hK2, h] with ω h1 h2
    refine tendsto_eLpNorm_sub_of_tsum_eLpNorm_ne_top one_le_two h2 ?_
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top one_le_two h2] with t ht
    rw [← tsum_eNorm_ne_top_iff_summable_norm] at ht
    refine (hlim t ω).congr fun n ↦ ?_
    rw [indicator_of_mem (by exact ht)]
    rfl
  refine ⟨fun t ω ↦ if t ≤ T then V t ω else 0, ⟨?_, ?_⟩, ?_⟩
  · simpa only [WithTop.coe_le_coe] using hV.ite_le (isStoppingTime_const ℱ T)
  · filter_upwards [hKV, hK2] with ω hω h2 S
    obtain ⟨n, hn⟩ := (hω.eventually_lt_const ENNReal.zero_lt_top).exists
    have hVm : AEStronglyMeasurable (V · ω) (Probability.timeMeasure T) :=
      hV.stronglyMeasurable_path.aestronglyMeasurable
    have h3 : MemLp (V · ω) 2 (Probability.timeMeasure T) := by
      have h4 := (h2 n).sub ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn)
      simpa using h4
    have h5 : (fun t ↦ if t ≤ T then V t ω else 0) = (Iic T).indicator (V · ω) := by
      ext t
      by_cases ht : t ≤ T <;> simp [ht]
    suffices h6 : MemLp (fun t ↦ if t ≤ T then V t ω else 0) 2 (Probability.timeMeasure S) by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc,
        Probability.timeMeasure_def] using h6
    rw [h5, memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet,
      Probability.timeMeasure_restrict_Iic]
    exact h3.mono_measure (Probability.timeMeasure_mono (min_le_left _ _))
  · filter_upwards [hKV] with ω hω
    refine hω.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [Probability.ae_mem_Ioc_timeMeasure T] with t ht
    simp [ht.2]

end TauCeti
