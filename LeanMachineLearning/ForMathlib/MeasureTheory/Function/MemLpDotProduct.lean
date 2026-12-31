/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.Lp.Pi

/-!
# Linear forms of independent coordinates in `Lᵖ`

If the coordinates of a random vector are independent and have a finite `p`-th moment, then every
linear form `x ↦ a ⬝ᵥ x` has a finite `p`-th moment. The coordinates can have different laws. More
generally, this holds for a product of finite measures.

## Main results

* `MeasureTheory.memLp_dotProduct_pi`
-/

public section

open scoped ENNReal Matrix

namespace MeasureTheory

/-- **A linear form of independent coordinates is in `Lᵖ`** if every coordinate is. -/
theorem memLp_dotProduct_pi {ι R : Type*} [Fintype ι] [NormedRing R] [MeasurableSpace R]
    {ρ : ι → Measure R} [∀ i, IsFiniteMeasure (ρ i)] {p : ℝ≥0∞}
    (h : ∀ i, MemLp id p (ρ i)) (a : ι → R) :
    MemLp (fun x : ι → R => a ⬝ᵥ x) p (Measure.pi ρ) :=
  memLp_finsetSum _ fun i _ =>
    MemLp.const_mul (f := fun x : ι → R => x i)
      (TauCeti.memLp_comp_eval ρ (fun _ _ => inferInstance) (h i)) (a i)

end MeasureTheory
