/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurability of the squared fiber masses

For random weights `a ω : X → ℝ≥0∞` on a countable type and a map `g : X → Y`, the sum of the
squared masses of the fibers of `g` is measurable, and so is its normalized form. See
`ENNReal.tsum_sq_tsum_ite_fiber_div` for the normalized form as a probability.

## Main declarations

* `Measurable.tsum_sq_tsum_ite_fiber`: the sum of the squared masses.
* `Measurable.tsum_sq_tsum_ite_fiber_div`: the normalized form.
-/

@[expose] public section

open scoped ENNReal

variable {Ω X Y : Type*} [MeasurableSpace Ω] [Countable X] [Countable Y] [DecidableEq Y]
  {a : Ω → X → ℝ≥0∞}

/-- The sum of the squared fiber masses of random weights is measurable. -/
theorem Measurable.tsum_sq_tsum_ite_fiber (ha : ∀ x, Measurable fun ω => a ω x) (g : X → Y) :
    Measurable fun ω => ∑' y, (∑' x, if g x = y then a ω x else 0) ^ 2 :=
  .tsum fun y => (Measurable.tsum fun x =>
    Measurable.ite (.const (g x = y)) (ha x) measurable_const).pow_const 2

/-- The normalized sum of the squared fiber masses of random weights is measurable. -/
theorem Measurable.tsum_sq_tsum_ite_fiber_div (ha : ∀ x, Measurable fun ω => a ω x) (g : X → Y) :
    Measurable fun ω =>
      (∑' y, (∑' x, if g x = y then a ω x else 0) ^ 2) / (∑' x, a ω x) ^ 2 :=
  (Measurable.tsum_sq_tsum_ite_fiber ha g).div ((Measurable.tsum ha).pow_const 2)
