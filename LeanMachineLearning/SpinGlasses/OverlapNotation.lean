/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Notation for the overlap of two Ising configurations

`overlap[N, σ, τ]` stands for the overlap `N⁻¹ σ ⬝ τ` of two configurations `σ τ : Fin N → ℤˣ`.
The notation is scoped in `SpinGlasses.IsingPerturbation`. The general facts about overlaps are
in `SpinGlasses/Basic.lean`.
-/

public section

namespace SpinGlasses.IsingPerturbation

open scoped Matrix

/-- The overlap `R(σ, τ) = N⁻¹ σ ⬝ τ`. -/
scoped notation "overlap[" N ", " σ ", " τ "]" =>
  ((N : ℕ) : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))

end SpinGlasses.IsingPerturbation
