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
  ext s hs
  rw [smul_apply, uniformOn_univ, smul_eq_mul, ENNReal.mul_div_cancel (by simp) (by simp),
    Measure.count_apply_finite' s.toFinite hs]
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply' _ hs]
  simp only [Set.indicator, Pi.one_apply, Finset.sum_boole]
  congr 2
  ext
  simp

end ProbabilityTheory
