/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Integrability of countable suprema

## Main results

* `MeasureTheory.integrable_iSup_of_abs_le`: the supremum of a countable family of real functions
  with a common integrable envelope is integrable.
-/

public section

namespace MeasureTheory

variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The supremum of a countable family of real functions with a common integrable envelope is
integrable. -/
theorem integrable_iSup_of_abs_le {f : ι → Ω → ℝ} (hf : ∀ i, AEMeasurable (f i) μ) {B : Ω → ℝ}
    (hB : Integrable B μ) (h : ∀ᵐ ω ∂μ, ∀ i, |f i ω| ≤ B ω) :
    Integrable (fun ω => ⨆ i, f i ω) μ := by
  refine hB.norm.mono' (AEMeasurable.iSup hf).aestronglyMeasurable ?_
  filter_upwards [h] with ω hω
  simp only [Real.norm_eq_abs]
  cases isEmpty_or_nonempty ι
  · simp
  · exact abs_iSup_le fun i => (hω i).trans (le_abs_self _)

end MeasureTheory
