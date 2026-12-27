/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Comparing a tilted measure with the original measure

If the exponent `g` is at most `b`, the measure `μ.tilted g` is at most `exp b / Z` times `μ`, where
`Z = ∫ exp g dμ`. If `g` is at least `a`, it is at least `exp a / Z` times `μ`. The quotient of the
two factors is `exp (b - a)` and does not depend on `Z`.

## Main results

* `MeasureTheory.tilted_le_smul`, `MeasureTheory.smul_le_tilted`: the two bounds.
-/

open Real
open scoped NNReal ENNReal

public section

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {g : α → ℝ}

/-- A measure tilted by an exponent that is at most `b` is at most `exp b / ∫ exp g dμ` times the
measure. -/
theorem tilted_le_smul {b : ℝ} (hg : ∀ᵐ x ∂μ, g x ≤ b) :
    μ.tilted g ≤ (exp b / ∫ x, exp (g x) ∂μ).toNNReal • μ := by
  change μ.withDensity _ ≤ ENNReal.ofReal _ • μ
  rw [← withDensity_const]
  refine withDensity_mono (hg.mono fun x h ↦ ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (exp_le_exp.2 h) (integral_nonneg fun _ ↦ (exp_pos _).le)

/-- A measure tilted by an exponent that is at least `a` is at least `exp a / ∫ exp g dμ` times the
measure. -/
theorem smul_le_tilted {a : ℝ} (hg : ∀ᵐ x ∂μ, a ≤ g x) :
    (exp a / ∫ x, exp (g x) ∂μ).toNNReal • μ ≤ μ.tilted g := by
  change ENNReal.ofReal _ • μ ≤ μ.withDensity _
  rw [← withDensity_const]
  refine withDensity_mono (hg.mono fun x h ↦ ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (exp_le_exp.2 h) (integral_nonneg fun _ ↦ (exp_pos _).le)

end MeasureTheory
