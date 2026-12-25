/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The transfer-matrix identity

The sum over all sequences `s₀, …, s_m` of states of the product of the weights of consecutive
states, with boundary weights at the two ends, is the matrix element `u ⬝ᵥ (M ^ m *ᵥ v)`. This is
how partition functions of one-dimensional and strip systems are computed.

## Main results

* `Matrix.sum_mul_prod_mul_eq_dotProduct_pow_mulVec`: the transfer-matrix identity.

## References

* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Chapter 3 (the transfer matrix of the one-dimensional Ising model).
-/

public section

open Finset

namespace Matrix

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

/-- **The transfer-matrix identity**: a sum over paths of length `m` of products of the entries of
`M`, weighted by `u` at the start and `v` at the end, is `u ⬝ᵥ (M ^ m *ᵥ v)`. -/
theorem sum_mul_prod_mul_eq_dotProduct_pow_mulVec (M : Matrix α α R) (u v : α → R) (m : ℕ) :
    ∑ s : Fin (m + 1) → α,
        u (s 0) * (∏ i : Fin m, M (s i.castSucc) (s i.succ)) * v (s (Fin.last m)) =
      u ⬝ᵥ (M ^ m *ᵥ v) := by
  induction m generalizing u with
  | zero =>
    rw [pow_zero, one_mulVec, dotProduct]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun s ↦ by simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, dotProduct_mulVec, ← ih,
      ← (Fin.consEquiv fun _ : Fin (m + 2) ↦ α).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [vecMul, dotProduct, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_succ, Fin.castSucc_succ, ← Fin.succ_last]
    ring

end Matrix
