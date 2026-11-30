/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# Dot products on sums of index types
-/

@[expose] public section

open scoped Matrix

/-- Adding separate coordinates of equal weight to two rescaled vectors preserves their
orthogonality and scales the difference of their pairings by `a ^ 2`. -/
theorem dotProduct_sub_dotProduct_sumElim_smul {K R : Type*} [Fintype K] [CommRing R]
    (a s : R) (x x' y : K → R) :
    let X : (K → R) → K ⊕ Fin 2 → R := fun z => Sum.elim (a • z) ![s, 0]
    let Y : K ⊕ Fin 2 → R := Sum.elim (a • y) ![0, s]
    X x ⬝ᵥ X x' - Y ⬝ᵥ Y = a ^ 2 * (x ⬝ᵥ x' - y ⬝ᵥ y) ∧
      X x ⬝ᵥ Y = a ^ 2 * (x ⬝ᵥ y) := by
  intro X Y
  simp only [X, Y, sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Matrix.cons_dotProduct_cons, Matrix.dotProduct_of_isEmpty]
  constructor <;> ring
