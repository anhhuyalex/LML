/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Events of two independent variables and their sections

For independent `Y` and `Z`, the probability of `(Y, Z) ∈ S` is the mean over `ω` of the
probability of the section `{ω' | (Y ω, Z ω') ∈ S}`: one conditions on `Y`. So a bound for the
sections gives a bound for the event.

## Main results

* `ProbabilityTheory.IndepFun.measure_prodMk_mem_eq_lintegral`: the formula.
* `ProbabilityTheory.IndepFun.measure_prodMk_mem_le_lintegral`: the bound, without measurability of
  the bounds for the sections.
* `ProbabilityTheory.IndepFun.measure_prodMk_mem_le`: the case of a constant bound.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.IndepFun

variable {Ω α β : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {P : Measure Ω} {Y : Ω → α} {Z : Ω → β} {S : Set (α × β)}

/-- **Conditioning on one of two independent variables**: the probability of an event of the pair
is the mean probability of its sections. -/
theorem measure_prodMk_mem_eq_lintegral [IsFiniteMeasure P] (h : IndepFun Y Z P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (hS : MeasurableSet S) :
    P {ω | (Y ω, Z ω) ∈ S} = ∫⁻ ω, P {ω' | (Y ω, Z ω') ∈ S} ∂P := by
  have hsec (y : α) : P.map Z (Prod.mk y ⁻¹' S) = P {ω | (y, Z ω) ∈ S} :=
    Measure.map_apply_of_aemeasurable hZ (measurable_prodMk_left hS)
  calc P {ω | (Y ω, Z ω) ∈ S} = P.map (fun ω => (Y ω, Z ω)) S :=
        (Measure.map_apply_of_aemeasurable (hY.prodMk hZ) hS).symm
    _ = ∫⁻ y, P.map Z (Prod.mk y ⁻¹' S) ∂P.map Y := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hY hZ).1 h, Measure.prod_apply hS]
    _ = ∫⁻ ω, P.map Z (Prod.mk (Y ω) ⁻¹' S) ∂P :=
        lintegral_map' (measurable_measure_prodMk_left hS).aemeasurable hY
    _ = _ := by simp only [hsec]

/-- **A bound from sections**: if the section of the event at `Y ω` has probability at most `B ω`,
for almost every `ω`, then the event has probability at most `∫⁻ B`. -/
theorem measure_prodMk_mem_le_lintegral [IsFiniteMeasure P] (h : IndepFun Y Z P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (hS : MeasurableSet S) {B : Ω → ℝ≥0∞}
    (hB : ∀ᵐ ω ∂P, P {ω' | (Y ω, Z ω') ∈ S} ≤ B ω) :
    P {ω | (Y ω, Z ω) ∈ S} ≤ ∫⁻ ω, B ω ∂P :=
  (h.measure_prodMk_mem_eq_lintegral hY hZ hS).trans_le (lintegral_mono_ae hB)

/-- If almost every section of an event of two independent variables has probability at most `q`,
then the event has probability at most `q`. -/
theorem measure_prodMk_mem_le [IsProbabilityMeasure P] (h : IndepFun Y Z P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (hS : MeasurableSet S) {q : ℝ≥0∞}
    (hq : ∀ᵐ ω ∂P, P {ω' | (Y ω, Z ω') ∈ S} ≤ q) : P {ω | (Y ω, Z ω) ∈ S} ≤ q :=
  (h.measure_prodMk_mem_le_lintegral hY hZ hS hq).trans_eq (by simp)

end ProbabilityTheory.IndepFun
