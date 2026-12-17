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

/-!
# Casts of units of `ℤ` into a ring

A unit of `ℤ` (a sign `±1`) cast into any (not necessarily associative) ring squares to one.
This is the cast form of Mathlib's `Int.units_coe_mul_self`, used for spin (hypercube)
coordinates.

## Main results

* `Int.cast_units_mul_self`: `(u : R) * (u : R) = 1` for `u : ℤˣ` and any `NonAssocRing R`.
* `Int.abs_units_cast_eq_one`: `|u| = 1` in any ordered ring.
* `Int.abs_sum_units_cast_le`, `Int.abs_sum_units_mul_units_le`: a sum of signs, or a scalar product
  of two families of signs, is at most the number of terms.
-/

@[expose] public section

namespace Int

/-- A unit of `ℤ` cast into any (not necessarily associative) ring squares to one. -/
theorem cast_units_mul_self {R : Type*} [NonAssocRing R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

variable {ι : Type*} [Fintype ι]

/-- The coordinates of a hypercube configuration have absolute value `1`, hence lie in
`[-1, 1]`, in any ordered ring. -/
theorem abs_units_cast_le_one {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (u : ℤˣ) :
    |((u : ℤ) : R)| ≤ 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The coordinates of a hypercube configuration have absolute value exactly `1`, in any ordered
ring. -/
theorem abs_units_cast_eq_one {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (u : ℤˣ) :
    |((u : ℤ) : R)| = 1 := by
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

/-- The product of two hypercube coordinates, shifted by `q ∈ [0, 1]`, has modulus at most `2`. -/
theorem abs_units_cast_mul_sub_le_two (u v : ℤˣ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) - q| ≤ 2 := by
  have hx : |((u : ℤ) : ℝ) * ((v : ℤ) : ℝ)| = 1 := by
    rw [abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, mul_one]
  exact (abs_sub _ _).trans (by
    rw [hx, abs_of_nonneg hq.1]
    exact ((add_le_add_right hq.2 1).trans_eq one_add_one_eq_two))

/-- The coordinates of a hypercube configuration square to `1`, in any ring. -/
theorem units_cast_sq {R : Type*} [Ring R] (u : ℤˣ) : ((u : ℤ) : R) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The absolute value of a sum of spin configurations is bounded by the cardinality of the
index type. -/
lemma abs_sum_units_cast_le (ε : ι → ℤˣ) :
    |∑ i, ((ε i : ℤ) : ℝ)| ≤ Fintype.card ι := by
  simpa using Finset.abs_sum_le_card_mul_of_abs_le (fun i => ((ε i : ℤ) : ℝ))
    (C := 1) (fun i => (abs_units_cast_eq_one _).le)

/-- The scalar product of two spin configurations is at most the number of spins. -/
theorem abs_sum_units_mul_units_le (σ τ : ι → ℤˣ) :
    |∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)| ≤ Fintype.card ι := by
  simpa using abs_sum_units_cast_le (σ * τ)

end Int
