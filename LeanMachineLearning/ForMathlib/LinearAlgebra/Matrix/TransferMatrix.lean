/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# The transfer-matrix identity

The sum over all sequences `s₀, …, s_m` of states of the product of the weights of consecutive
states, with boundary weights at the two ends, is the matrix element `u ⬝ᵥ (M ^ m *ᵥ v)`. This is
how partition functions of one-dimensional and strip systems are computed.

## Main results

* `Matrix.sum_mul_prod_mul_eq_dotProduct_pow_mulVec`: the transfer-matrix identity.
* `Matrix.sum_mul_prod_mul_apply_eq_sum`: the same with an observable at one site.
* `Matrix.dotProduct_symmetric_pow_mulVec`: its form for a symmetrized transfer matrix
  `√w(s) K(s, s') √w(s')`, where each state carries the weight `w`.
* `Matrix.sum_prod_mul_apply_eq_sum_pow_mulVec`: the same with an observable at one site.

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

/-- **A transfer matrix chain with an observable at one site.** The sum splits into the vector
propagated from the left end and the one propagated from the right end. -/
theorem sum_mul_prod_mul_apply_eq_sum (M : Matrix α α R) (u v g : α → R) {n : ℕ}
    (m : Fin (n + 1)) :
    ∑ s : Fin (n + 1) → α,
        u (s 0) * (∏ i : Fin n, M (s i.castSucc) (s i.succ)) * v (s (Fin.last n)) * g (s m) =
      ∑ a, g a * (u ᵥ* M ^ (m : ℕ)) a * (M ^ (n - m) *ᵥ v) a := by
  induction n generalizing u with
  | zero =>
    obtain rfl : m = 0 := Fin.eq_zero m
    rw [Fin.val_zero, Nat.sub_self, pow_zero, vecMul_one, one_mulVec]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun s ↦ ?_
    simp only [Fin.prod_univ_zero, mul_one, Equiv.funUnique_apply, Fin.default_eq_zero,
      Fin.last_zero]
    ring
  | succ n ih =>
    refine Fin.cases ?_ (fun m ↦ ?_) m
    · have h := sum_mul_prod_mul_eq_dotProduct_pow_mulVec M (fun a ↦ u a * g a) v (n + 1)
      rw [Fin.val_zero, Nat.sub_zero, pow_zero, vecMul_one]
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (h.trans
        (Finset.sum_congr rfl fun a _ ↦ by ring))
      ring
    · rw [Fin.val_succ, Nat.succ_sub_succ, pow_succ', ← vecMul_vecMul, ← ih (u ᵥ* M) m,
        ← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.castSucc_zero, ← Fin.succ_castSucc, ← Fin.succ_last, vecMul, dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by ring

omit [Fintype α] [DecidableEq α] in
/-- The weight of a path of the symmetrized transfer matrix is the product of the weights of its
states and of the interactions between consecutive states. -/
theorem sqrt_mul_prod_sqrt_mul_sqrt (w : α → ℝ) (hw : ∀ s, 0 ≤ w s) (K : Matrix α α ℝ)
    {m : ℕ} (s : Fin (m + 1) → α) :
    √(w (s 0)) *
        (∏ y : Fin m, √(w (s y.castSucc)) * K (s y.castSucc) (s y.succ) * √(w (s y.succ))) *
        √(w (s (Fin.last m))) =
      (∏ y, w (s y)) * ∏ y : Fin m, K (s y.castSucc) (s y.succ) := by
  have h1 : (∏ y : Fin m, √(w (s y.castSucc))) * √(w (s (Fin.last m))) =
      ∏ y, √(w (s y)) := (Fin.prod_univ_castSucc fun y ↦ √(w (s y))).symm
  have h2 : √(w (s 0)) * ∏ y : Fin m, √(w (s y.succ)) = ∏ y, √(w (s y)) :=
    (Fin.prod_univ_succ fun y ↦ √(w (s y))).symm
  have h3 : ∏ y, w (s y) = (∏ y, √(w (s y))) * ∏ y, √(w (s y)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun y _ ↦ (Real.mul_self_sqrt (hw _)).symm
  simp only [prod_mul_distrib]
  conv_rhs => rw [h3]
  nth_rewrite 1 [← h2]
  rw [← h1]
  ring

/-- The transfer-matrix identity for a symmetrized transfer matrix: with the square root of the
state weight at the two ends, the matrix element of a power is the sum over paths of the weights
`w` of all states times the interactions `K` of consecutive states. -/
theorem dotProduct_symmetric_pow_mulVec (w : α → ℝ) (hw : ∀ s, 0 ≤ w s) (K : Matrix α α ℝ)
    (m : ℕ) :
    (fun s ↦ √(w s)) ⬝ᵥ ((.of fun s s' ↦ √(w s) * K s s' * √(w s')) ^ m *ᵥ fun s ↦ √(w s)) =
      ∑ s : Fin (m + 1) → α, (∏ y, w (s y)) * ∏ y : Fin m, K (s y.castSucc) (s y.succ) := by
  rw [← sum_mul_prod_mul_eq_dotProduct_pow_mulVec]
  exact sum_congr rfl fun s _ ↦ sqrt_mul_prod_sqrt_mul_sqrt w hw K s

/-- **An observable at one site of a symmetric chain**: it is averaged against the product of the
two vectors propagated from the ends. -/
theorem sum_prod_mul_apply_eq_sum_pow_mulVec (w : α → ℝ) (hw : ∀ s, 0 ≤ w s)
    (K : Matrix α α ℝ) (hK : K.IsSymm) (g : α → ℝ) {n : ℕ} (m : Fin (n + 1)) :
    ∑ s : Fin (n + 1) → α,
        (∏ y, w (s y)) * (∏ y : Fin n, K (s y.castSucc) (s y.succ)) * g (s m) =
      ∑ a, g a *
        ((.of fun s s' ↦ √(w s) * K s s' * √(w s')) ^ (m : ℕ) *ᵥ fun s ↦ √(w s)) a *
        ((.of fun s s' ↦ √(w s) * K s s' * √(w s')) ^ (n - m) *ᵥ fun s ↦ √(w s)) a := by
  set A : Matrix α α ℝ := .of fun s s' ↦ √(w s) * K s s' * √(w s') with hA
  have hAs : Aᵀ = A := by
    ext s s'
    simp only [hA, transpose_apply, of_apply, hK.apply s s']
    ring
  have h := sum_mul_prod_mul_apply_eq_sum A (fun s ↦ √(w s)) (fun s ↦ √(w s)) g m
  rw [← mulVec_transpose, transpose_pow, hAs] at h
  rw [← h]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sqrt_mul_prod_sqrt_mul_sqrt w hw K s]
  rfl

end Matrix
