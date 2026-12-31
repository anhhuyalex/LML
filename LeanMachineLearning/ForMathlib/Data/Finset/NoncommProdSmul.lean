/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Finset.NoncommProd

/-!
# Scalars in a noncommutative product

The noncommutative analogue of `Finset.prod_smul`.

## Main results

* `Finset.noncommProd_smul`: the scalars come out of a noncommutative product.
-/

public section

namespace Finset

variable {ι M N : Type*} [CommMonoid M] [Monoid N] [MulAction M N] [IsScalarTower M N N]
  [SMulCommClass M N N]

/-- The scalars come out of a noncommutative product, as their product. -/
theorem noncommProd_smul (s : Finset ι) (b : ι → M) (f : ι → N)
    (h : (s : Set ι).Pairwise (Function.onFun Commute f))
    (h' : (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ b i • f i)) :
    s.noncommProd (fun i ↦ b i • f i) h' = (∏ i ∈ s, b i) • s.noncommProd f h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [noncommProd_cons, noncommProd_cons, prod_cons,
      ih (h.mono (by simp)) (h'.mono (by simp)), smul_mul_smul_comm]

end Finset
