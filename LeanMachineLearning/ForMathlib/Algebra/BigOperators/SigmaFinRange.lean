/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Sigma

/-!
# Sums over the terms `(I, a)`, `a < n I`

A family of blocks `I` with counts `n I` has the terms `(I, a)` with `a : Fin (n I)`; a sum over
the sigma type of terms is the double sum over blocks and `range (n I)`.  This is the translation
between the "sum over the terms `j`" of Talagrand's (6.73) and a sum over clauses of per-clause
sums.

* `Finset.sum_sigma_fin_eq_sum_range`:
  `∑ j : Σ I, Fin (n I), f j.1 j.2 = ∑ I, ∑ a ∈ range (n I), f I a`.
* `Fintype.card_sigma_fin`: the number of terms is `∑ I, n I`.
-/

@[expose] public section

open Finset

/-- A sum over the sigma type of terms `(I, a)`, `a < n I`, is the double sum with `range`. -/
theorem Finset.sum_sigma_fin_eq_sum_range {M : Type*} [Fintype M] {β : Type*} [AddCommMonoid β]
    (n : M → ℕ) (f : (I : M) → ℕ → β) :
    ∑ j : (Σ I : M, Fin (n I)), f j.1 j.2 = ∑ I, ∑ a ∈ range (n I), f I a := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun I _ => (Finset.sum_range fun a => f I a).symm

/-- The number of terms `(I, a)`, `a < n I`, is `∑ I, n I`. -/
theorem Fintype.card_sigma_fin {M : Type*} [Fintype M] (n : M → ℕ) :
    Fintype.card (Σ I : M, Fin (n I)) = ∑ I, n I := by
  simp [Fintype.card_sigma]
