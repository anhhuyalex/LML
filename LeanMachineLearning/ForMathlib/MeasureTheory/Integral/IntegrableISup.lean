/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Integrability of countable suprema

## Main results

* `MeasureTheory.integrable_iSup_of_abs_le`: the supremum of a countable family of real functions
  with a common integrable envelope is integrable.
* `MeasureTheory.integrable_iSup_of_le`: an integrable upper bound suffices if one of the functions
  is integrable.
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

/-- The supremum of a countable family of real functions with a common integrable upper bound is
integrable if one of the functions is integrable. -/
theorem integrable_iSup_of_le {f : ι → Ω → ℝ} (hf : ∀ i, AEMeasurable (f i) μ) {i₀ : ι}
    (h0 : Integrable (f i₀) μ) {B : Ω → ℝ} (hB : Integrable B μ)
    (h : ∀ᵐ ω ∂μ, ∀ i, f i ω ≤ B ω) : Integrable (fun ω => ⨆ i, f i ω) μ := by
  have := Nonempty.intro i₀
  refine Integrable.mono' (g := fun ω => |f i₀ ω| + |B ω|) (h0.abs.add hB.abs)
    (AEMeasurable.iSup hf).aestronglyMeasurable ?_
  filter_upwards [h] with ω hω
  have h1 : f i₀ ω ≤ ⨆ i, f i ω := le_ciSup ⟨B ω, Set.forall_mem_range.2 hω⟩ i₀
  have h2 : ⨆ i, f i ω ≤ B ω := ciSup_le hω
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith only [h1, neg_abs_le (f i₀ ω), abs_nonneg (B ω)]
  · linarith only [h2, le_abs_self (B ω), abs_nonneg (f i₀ ω)]

end MeasureTheory
