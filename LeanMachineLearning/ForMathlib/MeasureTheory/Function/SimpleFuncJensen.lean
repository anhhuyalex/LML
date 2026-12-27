/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc

/-!
# Jensen's inequality for functions with finitely many values

For a function with finitely many values, Jensen's inequality needs no continuity of the convex
function and no closed domain. In particular a concave function on `[0, ∞)` may jump at `0`.

## Main results

* `ConvexOn.map_integral_simpleFunc_le`, `ConcaveOn.integral_simpleFunc_le_map`.
-/

public section

open MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : Set E} {φ : E → ℝ}

/-- **Jensen's inequality** for a convex function on an arbitrary convex set and a function with
finitely many values. -/
theorem ConvexOn.map_integral_simpleFunc_le (hφ : ConvexOn ℝ s φ) (f : SimpleFunc α E)
    (hf : ∀ x, f x ∈ s) : φ (∫ x, f x ∂μ) ≤ ∫ x, φ (f x) ∂μ := by
  have h1 : ∑ y ∈ f.range, μ.real (f ⁻¹' {y}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ fun y _ => f.measurableSet_fiber y,
      f.coe_range, Set.preimage_range, probReal_univ]
  have h2 := f.integral_comp_eq_sum (μ := μ) φ
  have h3 := f.integral_comp_eq_sum (μ := μ) id
  simp only [id_eq] at h3
  rw [h2, h3]
  refine hφ.map_sum_le (fun _ _ => measureReal_nonneg) h1 fun y hy => ?_
  obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hy
  exact hf x

/-- **Jensen's inequality** for a concave function on an arbitrary convex set and a function with
finitely many values. -/
theorem ConcaveOn.integral_simpleFunc_le_map (hφ : ConcaveOn ℝ s φ) (f : SimpleFunc α E)
    (hf : ∀ x, f x ∈ s) : ∫ x, φ (f x) ∂μ ≤ φ (∫ x, f x ∂μ) := by
  have h := hφ.neg.map_integral_simpleFunc_le (μ := μ) f hf
  simpa [integral_neg] using h
