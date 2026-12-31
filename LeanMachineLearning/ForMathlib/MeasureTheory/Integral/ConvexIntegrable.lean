/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of a convex function of an integrable function

A convex function lies above an affine function. So `Φ ∘ X` is integrable as soon as `X` is
integrable and `Φ ∘ X` has an integrable upper bound.

## Main results

* `ConvexOn.integrable_comp_of_le`
-/

public section

open MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous convex function of an integrable function is integrable if it is bounded above by
an integrable function. -/
theorem ConvexOn.integrable_comp_of_le {Φ : E → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    (hΦc : Continuous Φ) {X : Ω → E} (hX : Integrable X μ) {Y : Ω → ℝ} (hY : Integrable Y μ)
    (h : ∀ᵐ ω ∂μ, Φ (X ω) ≤ Y ω) : Integrable (fun ω => Φ (X ω)) μ := by
  obtain ⟨l, c, hlc, -⟩ := hΦ.exists_affine_le_of_lt (𝕜 := ℝ) (Set.mem_univ 0) (sub_one_lt (Φ 0))
    isClosed_univ (hΦc.lowerSemicontinuous.lowerSemicontinuousOn _)
  exact integrable_of_le_of_le (hΦc.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun ω => hlc ⟨X ω, Set.mem_univ _⟩) h
    ((l.integrable_comp hX).add (integrable_const c)) hY
