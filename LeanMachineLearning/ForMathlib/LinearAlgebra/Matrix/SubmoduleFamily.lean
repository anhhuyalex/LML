/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Matrices whose entries lie in a multiplicative family of submodules

Given submodules `J i j` of an `R`-algebra `A` with `1 ∈ J i i` and `J i j * J j k ≤ J i k`, the
matrices with `M i j ∈ J i j` form a subalgebra. With `J i j = I ^ ρ i j` for an ideal `I` and a
subadditive `ρ` this is a filtration of the entries, with `J i j` equal to `⊤` or `⊥` it is block
diagonality, and with `J i j` spanned by monomials it is a grading.

## Main definitions

* `Matrix.subalgebraOfSubmodules`

## Main results

* `Matrix.exp_mem_subalgebraOfSubmodules`
* `Matrix.log_mem_subalgebraOfSubmodules`
* `Matrix.exp_apply_sub_apply_mem_pow`: the exponential to first order in a row and a column.
* `Matrix.log_apply_eq_zero_of_block`
-/

@[expose] public section

open Finset

section Block

variable {n κ R A : Type*} [DecidableEq κ] [CommSemiring R] [Semiring A] [Algebra R A]
  (c : n → κ)

/-- The diagonal entries of the family of block diagonality contain `1`. -/
lemma Submodule.one_mem_ite_top_bot (i : n) :
    (1 : A) ∈ if c i = c i then (⊤ : Submodule R A) else ⊥ := by
  rw [ite_eq_left rfl]
  exact Submodule.mem_top

/-- The family of block diagonality is multiplicative. -/
lemma Submodule.ite_top_bot_mul_le (i j k : n) :
    ((if c i = c j then (⊤ : Submodule R A) else ⊥) * if c j = c k then ⊤ else ⊥) ≤
      if c i = c k then ⊤ else ⊥ := by
  by_cases h₁ : c i = c j
  swap
  · simp [h₁]
  by_cases h₂ : c j = c k
  swap
  · simp [h₂]
  simp [h₁, h₂]

end Block

namespace Matrix

variable {n κ R A : Type*} [Fintype n] [DecidableEq n]

section Semiring

variable [CommSemiring R] [Semiring A] [Algebra R A]

/-- The matrices whose entry `(i, j)` lies in the submodule `J i j`. -/
def subalgebraOfSubmodules (J : n → n → Submodule R A) (hone : ∀ i, 1 ∈ J i i)
    (hmul : ∀ i j k, J i j * J j k ≤ J i k) : Subalgebra R (Matrix n n A) where
  carrier := {M | ∀ i j, M i j ∈ J i j}
  zero_mem' i j := zero_mem _
  add_mem' hM hN i j := add_mem (hM i j) (hN i j)
  algebraMap_mem' r i j := by
    rw [algebraMap_matrix_apply]
    split_ifs with h
    · rw [h, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (hone _)
    · exact zero_mem _
  one_mem' i j := by
    rw [Matrix.one_apply]
    split_ifs with h
    · exact h ▸ hone _
    · exact zero_mem _
  mul_mem' hM hN i k :=
    sum_mem fun j _ ↦ hmul i j k (Submodule.mul_mem_mul (hM i j) (hN j k))

variable {J : n → n → Submodule R A} {hone : ∀ i, 1 ∈ J i i}
  {hmul : ∀ i j k, J i j * J j k ≤ J i k} {M : Matrix n n A}

lemma mem_subalgebraOfSubmodules :
    M ∈ subalgebraOfSubmodules J hone hmul ↔ ∀ i j, M i j ∈ J i j := by rfl

lemma mem_subalgebraOfSubmodules_block [DecidableEq κ] (c : n → κ) :
    M ∈ subalgebraOfSubmodules (R := R) (fun i j ↦ if c i = c j then ⊤ else ⊥)
      (Submodule.one_mem_ite_top_bot c) (Submodule.ite_top_bot_mul_le c) ↔
      ∀ i j, c i ≠ c j → M i j = 0 := by
  refine forall₂_congr fun i j ↦ ?_
  by_cases h : c i = c j
  · simp [h]
  · simp [h]

end Semiring

section Exp

variable [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ R] [Algebra ℚ A]
  {J : n → n → Submodule R A} {hone : ∀ i, 1 ∈ J i i}
  {hmul : ∀ i j k, J i j * J j k ≤ J i k} {M : Matrix n n A}

/-- Rational multiples stay in the subalgebra of a family of submodules. -/
lemma rat_smul_mem_subalgebraOfSubmodules (hM : M ∈ subalgebraOfSubmodules J hone hmul) (q : ℚ) :
    q • M ∈ subalgebraOfSubmodules J hone hmul := fun i j ↦ by
  rw [Matrix.smul_apply, ← algebraMap_smul R q]
  exact Submodule.smul_mem _ _ (hM i j)

/-- The exponential stays in the subalgebra of a family of submodules. -/
theorem exp_mem_subalgebraOfSubmodules (hM : M ∈ subalgebraOfSubmodules J hone hmul) :
    IsNilpotent.exp M ∈ subalgebraOfSubmodules J hone hmul :=
  sum_mem fun k _ ↦ rat_smul_mem_subalgebraOfSubmodules (pow_mem hM k) _

/-- The logarithm stays in the subalgebra of a family of submodules. -/
theorem log_mem_subalgebraOfSubmodules (hM : M ∈ subalgebraOfSubmodules J hone hmul) :
    IsNilpotent.log M ∈ subalgebraOfSubmodules J hone hmul := by
  rw [IsNilpotent.log_def]
  exact sum_mem fun k _ ↦
    rat_smul_mem_subalgebraOfSubmodules (pow_mem (sub_mem hM (one_mem _)) k) _

end Exp

/-- The logarithm of a block diagonal matrix is block diagonal. -/
theorem log_apply_eq_zero_of_block [CommRing A] [Algebra ℚ A] (c : n → κ) {M : Matrix n n A}
    (h : ∀ i j, c i ≠ c j → M i j = 0) {i j : n} (hij : c i ≠ c j) :
    IsNilpotent.log M i j = 0 := by
  classical
  exact (mem_subalgebraOfSubmodules_block c).1
    (log_mem_subalgebraOfSubmodules (R := ℚ) ((mem_subalgebraOfSubmodules_block c).2 h)) i j hij

/-- **The exponential to first order in a row and a column**: if `W` has entries in `J` and the
couplings of the state `i` to the other states lie in `J ^ m`, then `exp W` and `W` agree modulo
`J ^ (m + 1)` between `i` and any other state. -/
theorem exp_apply_sub_apply_mem_pow [CommRing A] [Algebra ℚ A] {J : Ideal A} {m : ℕ}
    {W : Matrix n n A} (hn : IsNilpotent W) (hW : ∀ a b, W a b ∈ J) {i : n}
    (hrow : ∀ t, t ≠ i → W i t ∈ J ^ m) (hcol : ∀ t, t ≠ i → W t i ∈ J ^ m) {j : n}
    (hj : j ≠ i) :
    IsNilpotent.exp W i j - W i j ∈ J ^ (m + 1) ∧
      IsNilpotent.exp W j i - W j i ∈ J ^ (m + 1) := by
  have hpow (k : ℕ) : ∀ a b, (W ^ (k + 1)) a b ∈ J := fun a b ↦ by
    rw [pow_succ, Matrix.mul_apply]
    exact sum_mem fun c _ ↦ Ideal.mul_mem_left _ _ (hW c b)
  have hsmall (k : ℕ) : ∀ t, t ≠ i →
      (W ^ (k + 1)) i t ∈ J ^ m ∧ (W ^ (k + 1)) t i ∈ J ^ m := by
    induction k with
    | zero => simpa only [zero_add, pow_one] using fun t ht ↦ ⟨hrow t ht, hcol t ht⟩
    | succ k ih =>
      intro t ht
      constructor
      · rw [pow_succ, Matrix.mul_apply]
        refine sum_mem fun c _ ↦ ?_
        obtain rfl | hc := eq_or_ne c i
        · exact Ideal.mul_mem_left _ _ (hrow t ht)
        · exact Ideal.mul_mem_right _ _ (ih c hc).1
      · rw [pow_succ', Matrix.mul_apply]
        refine sum_mem fun c _ ↦ ?_
        obtain rfl | hc := eq_or_ne c i
        · exact Ideal.mul_mem_right _ _ (hcol t ht)
        · exact Ideal.mul_mem_left _ _ (ih c hc).2
  have htwo (k : ℕ) : (W ^ (k + 2)) i j ∈ J ^ (m + 1) ∧ (W ^ (k + 2)) j i ∈ J ^ (m + 1) := by
    constructor
    · rw [pow_succ W (k + 1), Matrix.mul_apply]
      refine sum_mem fun c _ ↦ ?_
      obtain rfl | hc := eq_or_ne c i
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (hpow k c c) (hrow j hj)
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (hsmall k c hc).1 (hW c j)
    · rw [pow_succ' W (k + 1), Matrix.mul_apply]
      refine sum_mem fun c _ ↦ ?_
      obtain rfl | hc := eq_or_ne c i
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (hcol j hj) (hpow k c c)
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (hW j c) (hsmall k c hc).2
  obtain ⟨k, hk⟩ := hn
  have hexp : IsNilpotent.exp W = ∑ l ∈ range (k + 2), (l.factorial : ℚ)⁻¹ • W ^ l :=
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right k 2) hk)
  have key (a b : n) (hab : a ≠ b) (h : ∀ l, (W ^ (l + 2)) a b ∈ J ^ (m + 1)) :
      IsNilpotent.exp W a b - W a b ∈ J ^ (m + 1) := by
    rw [hexp, Matrix.sum_apply, sum_range_succ', sum_range_succ']
    simp only [zero_add, pow_zero, pow_one, Matrix.smul_apply, one_apply_ne hab, smul_zero,
      add_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    exact sum_mem fun l _ ↦ Submodule.smul_of_tower_mem _ _ (h l)
  exact ⟨key i j hj.symm fun l ↦ (htwo l).1, key j i hj fun l ↦ (htwo l).2⟩

end Matrix
