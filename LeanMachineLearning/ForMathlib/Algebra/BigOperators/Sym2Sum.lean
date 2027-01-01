/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Prod
import TauCeti.Algebra.BigOperators.Sym

/-!
# Sums over ordered and over unordered pairs

An unordered pair comes from at most two ordered pairs, so a double sum of a nonnegative function of
unordered pairs is at most twice the sum over the unordered pairs. For a symmetric matrix this
compares the Frobenius norm with the Euclidean norm of the entries on and above the diagonal.

## Main results

* `Sym2.card_filter_mk_eq_le_two`: the number of ordered pairs with a given unordered pair.
* `Sym2.two_nsmul_sum_eq`: twice the sum over the unordered pairs is the double sum plus the sum
  over the diagonal.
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

/-- Twice the sum over the unordered pairs is the sum over the ordered pairs plus the sum over the
diagonal. -/
theorem two_nsmul_sum_eq {M : Type*} [AddCommMonoid M] (f : Sym2 ι → M) :
    2 • ∑ e, f e = ∑ i, ∑ j, f s(i, j) + ∑ i, f s(i, i) := by
  classical
  have h1 : ∑ i, ∑ j, f s(i, j) =
      ∑ i, ∑ j, (if i = j then 0 else f s(i, j)) + ∑ i, f s(i, i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add (f := fun j => ite _ _ _) _ (mem_univ i)]
    simp only [ite_true, add_zero]
    exact congrArg (· + _) (sum_congr rfl fun j hj => by simp [(ne_of_mem_erase hj).symm])
  have h2 : ∑ e with e.IsDiag, f e = ∑ i, f s(i, i) := by
    refine (sum_bij (fun i _ => s(i, i)) (by simp) (by simp) (fun e he => ?_) fun _ _ => rfl).symm
    induction e with | _ i j
    exact ⟨i, mem_univ _, by simp_all⟩
  rw [h1, Finset.sum_sum_ite_eq_two_nsmul_sum_sym2 univ f, sym2_univ, add_assoc]
  rw [← two_nsmul, ← h2, ← nsmul_add, add_comm, sum_filter_add_sum_filter_not]

/-- The double sum of a nonnegative function of unordered pairs is at most twice its sum over the
unordered pairs. -/
theorem sum_sum_mk_le_two_mul_sum {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : Sym2 ι → R} (hf : ∀ e, 0 ≤ f e) : ∑ i, ∑ j, f s(i, j) ≤ 2 * ∑ e, f e := by
  rw [two_mul, ← two_nsmul, two_nsmul_sum_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf _)

end Sym2
