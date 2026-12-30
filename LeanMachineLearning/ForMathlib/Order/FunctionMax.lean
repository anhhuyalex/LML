/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-!
# Monotone functions of the maximum of a tuple

A monotone function commutes with the maximum `Function.max` of a finite family. For a scaling
`t ↦ c t` with `c ≥ 0` or for the square root, this moves the function inside the maximum.

## Main results

* `Monotone.apply_max_eq`: `g (max f) = max (g ∘ f)` for monotone `g`.
-/

public section

/-- A monotone function of the maximum of a tuple is the maximum of its values. -/
theorem Monotone.apply_max_eq {ι α β : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α]
    [LinearOrder β] {g : α → β} (hg : Monotone g) (f : ι → α) :
    g (Function.max f) = Function.max fun i => g (f i) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ => hg (Function.le_max f i))
  obtain ⟨i, hi⟩ := exists_argmax f
  exact hi ▸ Function.le_max (fun i => g (f i)) i
