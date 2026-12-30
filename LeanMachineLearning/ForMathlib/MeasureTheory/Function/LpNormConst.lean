/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# The norm in `L ^ p` of a function plus a constant

On a probability space the norm in `L ^ p` of `f + c` is at most the norm of `f` plus the norm of
the constant `c`.

## Main results

* `MeasureTheory.eLpNorm_add_const_le`: the norm of a function plus a constant.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω ε : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace ε] [ESeminormedAddMonoid ε] {p : ℝ≥0∞}

/-- The norm in `L ^ p` of a function plus a constant on a probability space, for `p ≥ 1`. -/
theorem eLpNorm_add_const_le [ContinuousAdd ε] (f : Ω → ε) (c : ε) (hp : 1 ≤ p) :
    eLpNorm (fun x => f x + c) p μ ≤ eLpNorm f p μ + ‖c‖ₑ :=
  (eLpNorm_add_le hp).trans_eq
    (by rw [eLpNorm_const_of_isProbabilityMeasure c (one_pos.trans_le hp).ne'])

end MeasureTheory
