/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.UniformOn

/-!
# The uniform law on a finite type as a sum of Dirac masses

`card_smul_uniformOn_univ`: `#Ω • uniformOn univ = ∑ c, δ_c`, so that a finite uniform law is a
mixture of point masses.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

open scoped ENNReal in
/-- The uniform law on a finite nonempty type is the normalized sum of the Dirac masses. -/
theorem card_smul_uniformOn_univ {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] :
    (Fintype.card Ω : ℝ≥0∞) • uniformOn (Set.univ : Set Ω) = ∑ c, Measure.dirac c := by
  rw [uniformOn, cond, Measure.restrict_univ, smul_smul, Measure.count_univ]
  simp [Measure.count, ENNReal.mul_inv_cancel]

end ProbabilityTheory
