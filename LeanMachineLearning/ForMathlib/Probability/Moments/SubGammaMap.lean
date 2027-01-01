/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma

/-!
# Sub-gamma variables and image measures

A variable `X` is sub-gamma under the image `μ.map φ` exactly when `X ∘ φ` is sub-gamma under `μ`.

## Main results

* `TauCeti.hasSubgammaMGF_map`
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {φ : Ω → Ω'}
  {X : Ω' → ℝ} {v c : ℝ≥0}

/-- `X` is sub-gamma under the image measure `μ.map φ` exactly when `X ∘ φ` is sub-gamma under
`μ`. -/
theorem hasSubgammaMGF_map (hφ : AEMeasurable φ μ) (hX : AEMeasurable X (μ.map φ)) :
    HasSubgammaMGF X v c (μ.map φ) ↔ HasSubgammaMGF (X ∘ φ) v c μ := by
  have h (t : ℝ) : AEStronglyMeasurable (fun ω ↦ exp (t * X ω)) (μ.map φ) :=
    (hX.const_mul t).exp.aestronglyMeasurable
  simp only [hasSubgammaMGF_iff, mgf_map hφ (h _), integrable_map_measure (h _) hφ,
    Function.comp_def]

end TauCeti
