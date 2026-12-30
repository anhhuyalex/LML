/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Second order perturbation of an eigenvalue, modulo powers of an ideal

Let `N` be diagonal modulo an ideal `I`, with entries `d`, and let `d i - d s` be a unit for
`s ≠ i`. If the couplings of the state `i` to the other states lie in `I ^ m`, then an eigenvalue
`lam ≡ d i` with eigenvector `v i = 1` is given modulo `I ^ (2 * m + 1)` by the second order formula
`lam = N i i + ∑ s ≠ i, N i s * N s i / (d i - d s)`. No completeness or nilpotence is needed.

## Main results

* `Matrix.eigenvector_apply_mem_pow`
* `Matrix.eigenvalue_sub_second_order_mem_pow`
* `Matrix.mul_eigenvalue_sub_mem_pow`
* `Matrix.eigenvalue_sub_mem_pow_of_isUnit`: the eigenvalue near the isolated one is unique.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, the resolvent expansion in the proof of Lemma
  A.5.
-/

public section

open Finset

namespace Matrix

variable {n A : Type*} [Fintype n] [DecidableEq n] [CommRing A] {I : Ideal A} {N : Matrix n n A}
  {d v : n → A} {lam : A} {i : n} {m : ℕ}

/-- The rows of the eigenvalue equation away from the state `i`. -/
private lemma mul_eigenvector_apply_eq (hv : N.mulVec v = lam • v) (hvi : v i = 1) {s : n}
    (hs : s ≠ i) :
    (d i - d s) * v s =
      N s i + ∑ t ∈ univ.erase i, (N - diagonal d) s t * v t - (lam - d i) * v s := by
  have h : ∑ t, N s t * v t = lam * v s := congrFun hv s
  rw [← add_sum_erase _ _ (mem_univ i), hvi, mul_one] at h
  have hD : ∑ t ∈ univ.erase i, (N - diagonal d) s t * v t =
      (∑ t ∈ univ.erase i, N s t * v t) - d s * v s := by
    simp only [Matrix.sub_apply, sub_mul, sum_sub_distrib, diagonal_apply, ite_mul, zero_mul,
      sum_ite_eq, mem_erase, ne_eq, hs, not_false_eq_true, mem_univ, and_self, ite_true]
  rw [hD]
  linear_combination -h

/-- The components of the eigenvector away from `i` are as small as the couplings to `i`. -/
theorem eigenvector_apply_mem_pow (hN : ∀ s t, (N - diagonal d) s t ∈ I) (hlam : lam - d i ∈ I)
    (hu : ∀ s, s ≠ i → IsUnit (d i - d s)) (hv : N.mulVec v = lam • v) (hvi : v i = 1)
    (hrow : ∀ s, s ≠ i → N s i ∈ I ^ m) {s : n} (hs : s ≠ i) : v s ∈ I ^ m := by
  suffices ∀ k ≤ m, ∀ s, s ≠ i → v s ∈ I ^ k from this m le_rfl s hs
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk s hs
    refine (Ideal.unit_mul_mem_iff_mem _ (hu s hs)).1 ?_
    rw [mul_eigenvector_apply_eq hv hvi hs]
    have hsmall (t : n) (ht : t ≠ i) := ih (Nat.le_of_succ_le hk) t ht
    refine sub_mem (add_mem (Ideal.pow_le_pow_right hk (hrow s hs))
      (sum_mem fun t ht ↦ ?_)) ?_
    · rw [pow_succ']
      exact Ideal.mul_mem_mul (hN s t) (hsmall t (ne_of_mem_erase ht))
    · rw [pow_succ']
      exact Ideal.mul_mem_mul hlam (hsmall s hs)

/-- **Second order perturbation of an eigenvalue**, modulo `I ^ (2 * m + 1)`. -/
theorem eigenvalue_sub_second_order_mem_pow (hN : ∀ s t, (N - diagonal d) s t ∈ I)
    (hlam : lam - d i ∈ I) (hu : ∀ s, s ≠ i → IsUnit (d i - d s)) (hv : N.mulVec v = lam • v)
    (hvi : v i = 1) (hrow : ∀ s, s ≠ i → N s i ∈ I ^ m) (hcol : ∀ s, s ≠ i → N i s ∈ I ^ m) :
    lam - (N i i + ∑ s ∈ univ.erase i, N i s * N s i * Ring.inverse (d i - d s)) ∈
      I ^ (2 * m + 1) := by
  have hsmall (s : n) (hs : s ≠ i) := eigenvector_apply_mem_pow hN hlam hu hv hvi hrow hs
  have hfirst (s : n) (hs : s ≠ i) :
      v s - N s i * Ring.inverse (d i - d s) ∈ I ^ (m + 1) := by
    refine (Ideal.unit_mul_mem_iff_mem _ (hu s hs)).1 ?_
    rw [mul_sub, mul_eigenvector_apply_eq hv hvi hs, mul_left_comm,
      Ring.mul_inverse_cancel _ (hu s hs), mul_one, add_sub_assoc, add_sub_cancel_left]
    refine sub_mem (sum_mem fun t ht ↦ ?_) ?_
    · rw [pow_succ']
      exact Ideal.mul_mem_mul (hN s t) (hsmall t (ne_of_mem_erase ht))
    · rw [pow_succ']
      exact Ideal.mul_mem_mul hlam (hsmall s hs)
  have h : ∑ t, N i t * v t = lam * v i := congrFun hv i
  rw [← add_sum_erase _ _ (mem_univ i), hvi, mul_one, mul_one] at h
  rw [← h, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_mem fun s hs ↦ ?_
  have hs' := ne_of_mem_erase hs
  rw [mul_assoc, ← mul_sub, show 2 * m + 1 = m + (m + 1) by omega, pow_add]
  exact Ideal.mul_mem_mul (hcol s hs') (hfirst s hs')

/-- **The residue form of the second order formula**: if the states of `F` share the gap `δ` and
the other products of couplings are negligible, then multiplying by `δ` clears all denominators. -/
theorem mul_eigenvalue_sub_mem_pow (hN : ∀ s t, (N - diagonal d) s t ∈ I)
    (hlam : lam - d i ∈ I) (hu : ∀ s, s ≠ i → IsUnit (d i - d s)) (hv : N.mulVec v = lam • v)
    (hvi : v i = 1) (hrow : ∀ s, s ≠ i → N s i ∈ I ^ m) (hcol : ∀ s, s ≠ i → N i s ∈ I ^ m)
    {F : Finset n} (hiF : i ∉ F) {δ : A} (hF : ∀ s ∈ F, d i - d s = δ)
    (hout : ∀ s, s ≠ i → s ∉ F → N i s * N s i ∈ I ^ (2 * m + 1)) :
    δ * lam - (δ * N i i + ∑ s ∈ F, N i s * N s i) ∈ I ^ (2 * m + 1) := by
  have h := Ideal.mul_mem_left _ δ
    (eigenvalue_sub_second_order_mem_pow hN hlam hu hv hvi hrow hcol)
  have hsub : F ⊆ univ.erase i := fun s hs ↦
    mem_erase.2 ⟨fun hsi ↦ hiF (hsi ▸ hs), mem_univ s⟩
  have hrest : δ * ∑ s ∈ univ.erase i \ F, N i s * N s i * Ring.inverse (d i - d s) ∈
      I ^ (2 * m + 1) := by
    refine Ideal.mul_mem_left _ _ (sum_mem fun s hs ↦ Ideal.mul_mem_right _ _ ?_)
    exact hout s (ne_of_mem_erase (mem_sdiff.1 hs).1) (mem_sdiff.1 hs).2
  have hFsum : δ * ∑ s ∈ F, N i s * N s i * Ring.inverse (d i - d s) =
      ∑ s ∈ F, N i s * N s i := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    have hsi : s ≠ i := ne_of_mem_erase (hsub hs)
    rw [← hF s hs, mul_left_comm, Ring.mul_inverse_cancel _ (hu s hsi), mul_one]
  rw [← sum_sdiff hsub] at h
  convert add_mem h hrest using 1
  rw [← hFsum]
  ring

omit [DecidableEq n] in
/-- **Uniqueness of the eigenvalue near an isolated state**: if `T` is supported on the entry
`(i, i)` modulo `I`, then two eigenvectors with `i`th component one, whose eigenvalues are units,
have eigenvalues which agree modulo every power of `I`. -/
theorem eigenvalue_sub_mem_pow_of_isUnit {T : Matrix n n A}
    (hT : ∀ s t, s ≠ i ∨ t ≠ i → T s t ∈ I) {w : n → A} {mu : A} (hlam : IsUnit lam)
    (hmu : IsUnit mu) (hv : T.mulVec v = lam • v) (hvi : v i = 1) (hw : T.mulVec w = mu • w)
    (hwi : w i = 1) (k : ℕ) : lam - mu ∈ I ^ k := by
  classical
  have hrow (s : n) : ∑ t, T s t * v t = lam * v s := congrFun hv s
  have hrow' (s : n) : ∑ t, T s t * w t = mu * w s := congrFun hw s
  have hsmall (s : n) (hs : s ≠ i) : w s ∈ I := by
    refine (Ideal.unit_mul_mem_iff_mem _ hmu).1 ?_
    rw [← hrow']
    exact sum_mem fun t _ ↦ Ideal.mul_mem_right _ _ (hT s t (.inl hs))
  have hdiff (s : n) : lam * v s - mu * w s = ∑ t, T s t * (v t - w t) := by
    simp only [mul_sub, sum_sub_distrib, hrow, hrow']
  suffices lam - mu ∈ I ^ k ∧ ∀ s, v s - w s ∈ I ^ k from this.1
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hδ, hd⟩ := ih
    have hd' (s : n) : v s - w s ∈ I ^ (k + 1) := by
      obtain rfl | hs := eq_or_ne s i
      · rw [hvi, hwi, sub_self]
        exact zero_mem _
      refine (Ideal.unit_mul_mem_iff_mem _ hlam).1 ?_
      have h : lam * (v s - w s) = (∑ t, T s t * (v t - w t)) - (lam - mu) * w s := by
        rw [← hdiff]
        ring
      rw [h]
      refine sub_mem (sum_mem fun t _ ↦ ?_) ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (hT s t (.inl hs)) (hd t)
      · rw [pow_succ]
        exact Ideal.mul_mem_mul hδ (hsmall s hs)
    refine ⟨?_, hd'⟩
    have h := hdiff i
    rw [hvi, hwi, mul_one, mul_one] at h
    rw [h]
    refine sum_mem fun t _ ↦ ?_
    obtain rfl | ht := eq_or_ne t i
    · rw [hvi, hwi, sub_self, mul_zero]
      exact zero_mem _
    exact Ideal.pow_le_pow_right (show k + 1 ≤ 1 + (k + 1) by omega)
      (by
        rw [pow_add, pow_one]
        exact Ideal.mul_mem_mul (hT i t (.inr ht)) (hd' t))

end Matrix
