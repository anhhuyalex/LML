/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Powers of a weighted convolution matrix

A matrix `T s s' = D s * κ (s' - s)` over a finite abelian group describes a walk with steps
weighted by `κ` and positions weighted by `D`. The entries of its powers are sums over the steps.
This is the form of the transfer matrix of a lattice model written in the variables of its
high-temperature expansion.

## Main results

* `Matrix.pow_convolution_apply`: the entries of the powers as sums over the steps.
-/

public section

open Finset

namespace Matrix

variable {H R : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H] [CommSemiring R]

/-- The entries of the powers of a weighted convolution matrix, as sums over the steps of the walk:
the `t`-th position is `s` plus the first `t` steps. -/
theorem pow_convolution_apply (D κ : H → R) (N : ℕ) (s s' : H) :
    (of (fun a b ↦ D a * κ (b - a)) ^ N) s s' =
      ∑ h : Fin N → H with s + ∑ t, h t = s',
        ∏ t, D (s + ∑ u with u < t, h u) * κ (h t) := by
  induction N generalizing s with
  | zero =>
    rcases eq_or_ne s s' with rfl | hs
    · simp [filter_singleton]
    · simp [hs, filter_singleton]
  | succ N ih =>
    rw [pow_succ']
    change ∑ m, D s * κ (m - s) * (of (fun a b ↦ D a * κ (b - a)) ^ N) m s' = _
    rw [sum_filter, ← (Fin.consEquiv fun _ : Fin (N + 1) ↦ H).sum_comp,
      Fintype.sum_prod_type,
      ← Equiv.sum_comp (Equiv.addLeft s) fun m ↦
        D s * κ (m - s) * (of (fun a b ↦ D a * κ (b - a)) ^ N) m s']
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Equiv.coe_addLeft, add_sub_cancel_left, ih, mul_sum, sum_filter]
    refine sum_congr rfl fun h _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ (n := N), Fin.cons_zero, Fin.cons_succ,
      Fin.prod_univ_succ, ← add_assoc]
    refine if_congr Iff.rfl ?_ rfl
    have h0 : ({u | u < (0 : Fin (N + 1))} : Finset (Fin (N + 1))) = ∅ := by simp
    rw [h0, sum_empty, add_zero]
    refine congrArg _ (prod_congr rfl fun t _ ↦ ?_)
    rw [sum_filter, sum_filter, Fin.sum_univ_succ]
    simp [add_assoc]

end Matrix
