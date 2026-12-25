/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.CastCard

/-!
# Sums of constants and counting ordered pairs

* `Fintype.sum_const_eq_card_mul`: `∑ i, c = |ι| c` in a semiring.
* `Finset.cast_card_sigma_erase`: a finite set `s` has `|s| (|s| - 1)` ordered pairs of different
  elements.
-/

public section

/-- A constant summed over a finite type is the number of elements times the constant. -/
theorem Fintype.sum_const_eq_card_mul {ι A : Type*} [Fintype ι] [NonAssocSemiring A] (c : A) :
    ∑ _i : ι, c = Fintype.card ι * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The number of ordered pairs of two different elements of a finite set, in a ring. -/
theorem Finset.cast_card_sigma_erase {ι A : Type*} [DecidableEq ι] [Ring A] (s : Finset ι) :
    (((s.sigma fun a => s.erase a).card : ℕ) : A) = s.card * ((s.card : A) - 1) := by
  rw [Finset.card_sigma, Nat.cast_sum]
  exact (Finset.sum_eq_card_nsmul fun a ha => Finset.cast_card_erase_of_mem ha).trans
    (nsmul_eq_mul _ _)
