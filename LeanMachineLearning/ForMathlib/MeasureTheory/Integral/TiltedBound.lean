/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Tilted

/-!
# A uniform bound passes to averages and tilted averages

For any measure `ν` and function `e`, the tilted measure `ν.tilted e` is zero or a probability
measure, so a vector-valued observable of norm at most `M ≥ 0` has tilted average of norm at most
`M`.  No hypothesis on `ν` or on the integrability of `exp e` is needed.

## Main declarations

* `MeasureTheory.norm_integral_le_of_forall_norm_le`: the same bound for any measure that is zero
  or a probability measure;
* `MeasureTheory.norm_integral_tilted_le_of_forall_norm_le`: `‖∫ Y d(ν.tilted e)‖ ≤ M`;
* `MeasureTheory.abs_integral_tilted_le_of_forall_abs_le`: the same for real `f`,
  `|∫ f d(ν.tilted e)| ≤ M`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A uniform bound on an observable bounds its average** for a measure that is zero or a
probability measure.  The hypothesis `0 ≤ M` is needed only for the zero measure (it follows from
`hY` when the space is nonempty). -/
theorem norm_integral_le_of_forall_norm_le {ρ : Measure Ξ} [IsZeroOrProbabilityMeasure ρ]
    {Y : Ξ → E} {M : ℝ} (hM : 0 ≤ M) (hY : ∀ ξ, ‖Y ξ‖ ≤ M) : ‖∫ ξ, Y ξ ∂ρ‖ ≤ M :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ hY)).trans
    (mul_le_of_le_one_right hM measureReal_le_one)

/-- **A uniform bound on an observable bounds its tilted average**, for every measure `ν` and
tilting function `e` (the tilted measure is zero or a probability measure). -/
theorem norm_integral_tilted_le_of_forall_norm_le {ν : Measure Ξ} {e : Ξ → ℝ} {Y : Ξ → E}
    {M : ℝ} (hM : 0 ≤ M) (hY : ∀ ξ, ‖Y ξ‖ ≤ M) : ‖∫ ξ, Y ξ ∂ν.tilted e‖ ≤ M :=
  norm_integral_le_of_forall_norm_le hM hY

/-- **A uniform bound on a real observable bounds its tilted average in absolute value**, for every
measure `ν` and tilting function `e`. -/
theorem abs_integral_tilted_le_of_forall_abs_le {ν : Measure Ξ} {e : Ξ → ℝ} {f : Ξ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ ξ, |f ξ| ≤ M) : |∫ ξ, f ξ ∂ν.tilted e| ≤ M := by
  have h := norm_integral_tilted_le_of_forall_norm_le (ν := ν) (e := e) (Y := f) hM fun ξ => by
    simpa only [Real.norm_eq_abs] using hf ξ
  simpa only [Real.norm_eq_abs] using h

end MeasureTheory
