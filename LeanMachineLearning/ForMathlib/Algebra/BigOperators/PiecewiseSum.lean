/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Exchanging the two halves of a pair of configurations

For configurations `x z : ∀ i, β i` and a set `S` of coordinates, `S.piecewise x z` takes the
coordinates in `S` from `x` and the others from `z`.  The map
`(x, z) ↦ (S.piecewise x z, S.piecewise z x)` is an involution of the pairs of configurations, so
a sum over `x` of `F x` is the average over `z` of the sums over `x` of `F (S.piecewise x z)`.

## Main results

* `Finset.sum_piecewise_swap`: `∑ x, ∑ z, F (S.piecewise x z) = ∑ x, ∑ z, F x`;
* `Finset.sum_nonpos_of_forall_sum_piecewise_nonpos`: if `∑_x F (S.piecewise x z) ≤ 0` for every
  `z`, then `∑_x F x ≤ 0`.
-/

@[expose] public section

open Finset

namespace Finset

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]
  (S : Finset ι)

/-- **Exchanging the two halves of a pair of configurations** does not change a sum over the pairs:
`∑_{x, z} F (S.piecewise x z) = ∑_{x, z} F x`. -/
theorem sum_piecewise_swap {M : Type*} [AddCommMonoid M] (F : (∀ i, β i) → M) :
    ∑ x, ∑ z, F (S.piecewise x z) = ∑ x, ∑ _z : ∀ i, β i, F x := by
  rw [← Fintype.sum_prod_type' fun (x z : ∀ i, β i) => F (S.piecewise x z),
    ← Fintype.sum_prod_type' fun (x _ : ∀ i, β i) => F x]
  have hσ : Function.Involutive fun p : (∀ i, β i) × (∀ i, β i) =>
      (S.piecewise p.1 p.2, S.piecewise p.2 p.1) := fun p => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases hi : i ∈ S <;> simp [hi]
  exact Equiv.sum_comp (hσ.toPerm _) fun p => F p.1

/-- If the sum of `F (S.piecewise x z)` over `x` is nonpositive for every `z`, then so is the sum of
`F`: a sum over configurations is the average over `z` of these sums. -/
theorem sum_nonpos_of_forall_sum_piecewise_nonpos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (F : (∀ i, β i) → K) (h : ∀ z, ∑ x, F (S.piecewise x z) ≤ 0) :
    ∑ x, F x ≤ 0 := by
  rcases isEmpty_or_nonempty (∀ i, β i) with hne | hne
  · simp
  have h1 := sum_piecewise_swap S F
  have h2 : ∑ x, ∑ z, F (S.piecewise x z) ≤ 0 := by
    rw [sum_comm]
    exact sum_nonpos fun z _ => h z
  rw [h1] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h2
  exact nonpos_of_mul_nonpos_right h2 (Nat.cast_pos.2 Fintype.card_pos)

end Finset
