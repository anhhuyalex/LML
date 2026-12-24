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

/-- The scalar product with `z` of the combination `A ∑ e, c e • 1_{κ e}` of unit vectors. -/
theorem mul_sum_ite_dotProduct {E K R : Type*} [Fintype E] [Fintype K] [DecidableEq K]
    [CommSemiring R] (A : R) (c : E → R) (κ : E → K) (z : K → R) :
    (fun k => A * ∑ e, c e * (if k = κ e then 1 else 0)) ⬝ᵥ z = ∑ e, c e * (A * z (κ e)) := by
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single (κ e) (fun k _ hk => by simp [hk]) (by simp)]
  simp only [ite_true, mul_one]
  ring
