/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Basic

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.GrowthConvergence

/-!
# Limits of measures on a compact set

Finite measures of bounded mass on one compact set have a limit along every ultrafilter. Continuous
functions are bounded on the compact set, so the convergence holds with every growth.

## Main results

* `MeasureTheory.exists_tendstoWithGrowth_of_isCompact`
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace MeasureTheory

/-- **Compactness for measures on one compact set.** If the measures `νs i` have mass at most `C`
and no mass outside a compact set `S`, for all `i` in a set of the ultrafilter `U`, then they
converge along `U` to a measure with the same properties, with every growth `w`. -/
theorem exists_tendstoWithGrowth_of_isCompact {ι X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {U : Ultrafilter ι} {νs : ι → Measure X} {S : Set X}
    (hS : IsCompact S) {C : ℝ≥0} (hC : ∀ᶠ i in U, νs i univ ≤ C)
    (h : ∀ᶠ i in U, νs i Sᶜ = 0) (w : X → ℝ) :
    ∃ ν : Measure X, ν univ ≤ C ∧ ν Sᶜ = 0 ∧ TendstoWithGrowth w νs U ν := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hm := hS.measurableSet
  have hle (i : ι) : (νs i).comap ((↑) : S → X) univ ≤ νs i univ := by
    rw [comap_subtypeVal_apply hm]
    exact measure_mono (subset_univ _)
  -- the measures on `S`, with the value zero where the mass is large
  have hex (i : ι) : ∃ m : FiniteMeasure S, νs i univ ≤ C →
      (m : Measure S) = (νs i).comap (↑) ∧ m.mass ≤ C := by
    by_cases hi : νs i univ ≤ C
    · let m : FiniteMeasure S := ⟨(νs i).comap (↑),
        ⟨((hle i).trans hi).trans_lt ENNReal.coe_lt_top⟩⟩
      exact ⟨m, fun _ => ⟨rfl, ENNReal.coe_le_coe.1
        ((FiniteMeasure.ennreal_mass (μ := m)).trans_le ((hle i).trans hi))⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose μ hμ using hex
  obtain ⟨μ₀, hμ₀, hlim⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace S
    C).ultrafilter_le_nhds (U.map μ) (le_principal_iff.2 (hC.mono fun i hi => (hμ i hi).2))
  refine ⟨(μ₀ : Measure S).map (↑), ?_, ?_, tendstoWithGrowth_iff.2 fun f hf _ => ?_⟩
  · rw [Measure.map_apply measurable_subtypeVal .univ, preimage_univ, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 hμ₀
  · rw [Measure.map_apply measurable_subtypeVal hm.compl]
    simp
  · have h1 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (show Tendsto μ U (𝓝 μ₀) from
      hlim) (BoundedContinuousFunction.mkOfCompact ⟨fun x : S => f x,
        hf.comp continuous_subtypeVal⟩)
    rw [integral_map measurable_subtypeVal.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
    refine h1.congr' ?_
    filter_upwards [hC, h] with i hi hi'
    rw [(hμ i hi).1]
    refine (integral_subtype_comap hm f).trans ?_
    rw [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hi' |>.mono
      fun x hx => not_not.1 hx)]

end MeasureTheory
