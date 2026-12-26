/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Prod

/-!
# Sums over ordered and over unordered pairs

An unordered pair comes from at most two ordered pairs, so a double sum of a nonnegative function of
unordered pairs is at most twice the sum over the unordered pairs. For a symmetric matrix this
compares the Frobenius norm with the Euclidean norm of the entries on and above the diagonal.

## Main results

* `Sym2.card_filter_mk_eq_le_two`: the number of ordered pairs with a given unordered pair.
* `Sym2.sum_sum_mk_le_two_mul_sum`: the comparison of the sums.
-/

public section

open Finset

namespace Sym2

variable {ι : Type*} [Fintype ι]

/-- An unordered pair comes from at most two ordered pairs. -/
theorem card_filter_mk_eq_le_two [DecidableEq ι] (e : Sym2 ι) :
    #{p : ι × ι | s(p.1, p.2) = e} ≤ 2 := by
  induction e with | _ i j
  refine (card_le_card (t := {(i, j), (j, i)}) fun p hp => ?_).trans card_le_two
  simpa [Prod.ext_iff] using (mem_filter.1 hp).2

/-- The double sum of a nonnegative function of unordered pairs is at most twice its sum over the
unordered pairs. -/
theorem sum_sum_mk_le_two_mul_sum {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : Sym2 ι → R} (hf : ∀ e, 0 ≤ f e) : ∑ i, ∑ j, f s(i, j) ≤ 2 * ∑ e, f e := by
  classical
  rw [← sum_product', univ_product_univ, ← sum_fiberwise (g := fun p : ι × ι => s(p.1, p.2)),
    mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [sum_congr rfl fun p hp => congrArg f (mem_filter.1 hp).2, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right 
    ((Nat.mono_cast (card_filter_mk_eq_le_two e)).trans_eq Nat.cast_ofNat) (hf e)

end Sym2
