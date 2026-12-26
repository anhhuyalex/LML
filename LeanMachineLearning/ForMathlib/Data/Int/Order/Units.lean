/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Ring.Int.Units

/-!
# Casts of units of `ℤ` into a ring

A unit of `ℤ` (a sign `±1`) cast into any (not necessarily associative) ring squares to one.
This is the cast form of Mathlib's `Int.units_coe_mul_self`, used for spin (hypercube)
coordinates.

## Main results

* `Int.cast_units_mul_self`: `(u : R) * (u : R) = 1` for `u : ℤˣ` and any `NonAssocRing R`.
* `Int.abs_units_cast_le_one`: `|u| ≤ 1` in any ordered ring; in a commutative ring Mathlib has
  `|u| = 1` as `abs_unit_intCast`.
* `Int.abs_units_cast_sub_le_two`: two signs differ by at most `2`.
* `Int.abs_mul_units_cast_mul_units_cast`: multiplication by two signs does not change `|x|`.
* `Int.units_cast_mul_mul_le`: `u * c * x ≤ c * |x|` for a sign `u` and `0 ≤ c`.
* `Int.abs_sum_units_cast_le`, `Int.abs_sum_units_mul_units_le`: a sum of signs, or a scalar product
  of two families of signs, is at most the number of terms.
* `Int.abs_prod_units_cast_sub_le_two_pow`, `Int.prod_units_cast_sub_sq_le_four_pow`: a product of
  `k` differences of signs is at most `2 ^ k`, and the product of their squares at most `4 ^ k`.
-/

@[expose] public section

namespace Int


variable {ι : Type*} [Fintype ι]

/-- The coordinates of a hypercube configuration have absolute value `1`, hence lie in
`[-1, 1]`, in any ordered ring. -/
theorem abs_units_cast_le_one {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (u : ℤˣ) :
    |((u : ℤ) : R)| ≤ 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The coordinates of a hypercube configuration are `1` or `-1`, in any ring. -/
theorem units_cast_eq_one_or {R : Type*} [Ring R] (u : ℤˣ) :
    ((u : ℤ) : R) = 1 ∨ ((u : ℤ) : R) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The product of two hypercube coordinates is `1` or `-1`, in any ring. -/
theorem units_cast_mul_eq_one_or {R : Type*} [Ring R] (u v : ℤˣ) :
    ((u : ℤ) : R) * ((v : ℤ) : R) = 1 ∨ ((u : ℤ) : R) * ((v : ℤ) : R) = -1 := by
  rcases units_cast_eq_one_or (R := R) u with h | h <;>
    rcases units_cast_eq_one_or (R := R) v with h' | h' <;>
    simp [h, h']

/-- The product of two hypercube coordinates, shifted by `q ∈ [0, 1]`, has modulus at most `2`, in
any ordered ring. -/
theorem abs_units_cast_mul_sub_le_two {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (u v : ℤˣ) {q : R} (hq : q ∈ Set.Icc (0 : R) 1) :
    |((u : ℤ) : R) * ((v : ℤ) : R) - q| ≤ 2 := by
  rw [← one_add_one_eq_two]
  refine (abs_sub _ _).trans (add_le_add ?_ ((abs_of_nonneg hq.1).trans_le hq.2))
  rcases units_cast_mul_eq_one_or (R := R) u v with h | h <;> simp [h]

/-- Two signs differ by at most `2`, in any ordered ring. -/
theorem abs_units_cast_sub_le_two {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (u v : ℤˣ) : |((u : ℤ) : R) - ((v : ℤ) : R)| ≤ 2 := by
  rw [← one_add_one_eq_two]
  exact (abs_sub _ _).trans (add_le_add (abs_units_cast_le_one u) (abs_units_cast_le_one v))

/-- Multiplication by two signs does not change the absolute value, in any ordered commutative
ring. -/
theorem abs_mul_units_cast_mul_units_cast {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] (x : R) (u v : ℤˣ) : |x * ((u : ℤ) : R) * ((v : ℤ) : R)| = |x| := by
  rw [abs_mul, abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one, mul_one]

/-- A sign times a nonnegative constant times `x` is at most the constant times `|x|`, in any
ordered commutative ring. -/
theorem units_cast_mul_mul_le {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] (u : ℤˣ)
    {c : R} (hc : 0 ≤ c) (x : R) : ((u : ℤ) : R) * c * x ≤ c * |x| :=
  (le_abs_self _).trans_eq (by simp only [abs_mul, abs_unit_intCast, one_mul, abs_of_nonneg hc])

/-- The coordinates of a hypercube configuration square to `1`, in any ring. -/
theorem units_cast_sq {R : Type*} [Ring R] (u : ℤˣ) : ((u : ℤ) : R) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The absolute value of a sum of spin configurations is bounded by the cardinality of the
index type, in any ordered ring. -/
lemma abs_sum_units_cast_le {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (ε : ι → ℤˣ) :
    |∑ i, ((ε i : ℤ) : R)| ≤ Fintype.card ι := by
  simpa using Finset.abs_sum_le_card_mul_of_abs_le (fun i => ((ε i : ℤ) : R))
    (C := 1) fun i => abs_units_cast_le_one _

/-- The scalar product of two spin configurations is at most the number of spins, in any ordered
ring. -/
theorem abs_sum_units_mul_units_le {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (σ τ : ι → ℤˣ) : |∑ i, ((σ i : ℤ) : R) * ((τ i : ℤ) : R)| ≤ Fintype.card ι := by
  simpa using abs_sum_units_cast_le (R := R) (σ * τ)

/-- A product of differences of two families of signs is at most `2 ^ k` in absolute value, where
`k` is the number of factors, in any ordered commutative ring. -/
theorem abs_prod_units_cast_sub_le_two_pow {κ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset κ) (u v : κ → ℤˣ) :
    |∏ i ∈ s, (((u i : ℤ) : R) - ((v i : ℤ) : R))| ≤ 2 ^ s.card :=
  Finset.abs_prod_le_pow_card s fun _ _ => abs_units_cast_sub_le_two _ _

/-- A product of `k` squared differences of signs is at most `4 ^ k`, in any ordered commutative
ring. -/
theorem prod_units_cast_sub_sq_le_four_pow {κ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset κ) (u v : κ → ℤˣ) :
    ∏ i ∈ s, (((u i : ℤ) : R) - ((v i : ℤ) : R)) ^ 2 ≤ 4 ^ s.card := by
  rw [Finset.prod_pow, show (4 : R) = 2 ^ 2 by norm_num, pow_right_comm]
  exact sq_le_sq' (abs_le.1 (abs_prod_units_cast_sub_le_two_pow s u v)).1
    (abs_le.1 (abs_prod_units_cast_sub_le_two_pow s u v)).2

end Int
