/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Data.Matrix.Mul

/-!
# Measurability of dot products

The dot product of two measurable vector-valued maps is measurable, over any type with
measurable addition and multiplication.
-/

@[expose] public section

/-- The dot product of measurable vector-valued maps is measurable. -/
@[fun_prop]
theorem Measurable.dotProduct {α ι R : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace R] [AddCommMonoid R] [Mul R] [MeasurableAdd₂ R] [MeasurableMul₂ R]
    {u v : α → ι → R} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => u a ⬝ᵥ v a := by
  simp only [_root_.dotProduct]
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_pi_apply k).comp hu).mul ((measurable_pi_apply k).comp hv)
