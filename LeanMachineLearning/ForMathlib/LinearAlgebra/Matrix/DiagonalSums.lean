/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
# Sums over a diagonal matrix

For a constant diagonal matrix `Matrix.diagonal fun _ => q` on a finite type with `n` elements:
`∑ₐ qₐₐ = n q`, `∑_{a,b} qₐᵦ² = n q²`, and over the upper triangle `a ≤ b`
`∑_{a≤b} (c δ)ₐᵦ qₐᵦ = n c q`.  These are the bookkeeping sums of the replica symmetric ansatz.
-/

@[expose] public section

open Finset

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Over the upper triangle `a ≤ b`, `∑ (c δ)ₐᵦ (q δ)ₐᵦ = n c q`: the diagonal is the only
contribution. -/
theorem sum_filter_le_diagonal_mul_diagonal [LinearOrder ι] (c q : R) :
    ∑ p ∈ univ.filter fun p : ι × ι => p.1 ≤ p.2,
      (Matrix.diagonal fun _ : ι => c) p.1 p.2 *
        (Matrix.diagonal fun _ : ι => q) p.1 p.2 = Fintype.card ι * (c * q) := by
  have hite : ∀ x y : ι, (if x ≤ y then
      (if x = y then (if x = y then c * q else 0) else 0) else 0) =
      if x = y then c * q else 0 := fun x y => by
    by_cases h : x = y <;> simp [h]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Matrix.diagonal_apply]
  simp
  simp only [hite]
  simp

/-- `∑ₐ qₐₐ = n q` for the constant diagonal matrix `q δ`. -/
theorem sum_diagonal_apply_self [DecidableEq ι] (q : R) :
    ∑ a : ι, (Matrix.diagonal fun _ : ι => q) a a = Fintype.card ι * q := by
  simp

/-- `∑_{a,b} qₐᵦ² = n q²` for the constant diagonal matrix `q δ`. -/
theorem sum_sq_diagonal_apply [DecidableEq ι] (q : R) :
    ∑ a : ι, ∑ b : ι, (Matrix.diagonal fun _ : ι => q) a b ^ 2 = Fintype.card ι * q ^ 2 := by
  simp [Matrix.diagonal_apply, apply_ite (fun t : R => t ^ 2)]
