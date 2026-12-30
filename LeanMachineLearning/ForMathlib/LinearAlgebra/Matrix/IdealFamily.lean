/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Matrices whose entries lie in a multiplicative family of ideals

Given ideals `J i j` with `J i i = ⊤` and `J i j * J j k ≤ J i k`, the matrices with
`M i j ∈ J i j` form a subalgebra. With `J i j = I ^ ρ i j` for a subadditive `ρ` this is a
filtration of the entries, and with `J i j` equal to `⊤` or `⊥` it is block diagonality.

## Main definitions

* `Matrix.idealFamilySubalgebra`

## Main results

* `Matrix.exp_mem_idealFamilySubalgebra`
* `Matrix.log_mem_idealFamilySubalgebra`
* `Matrix.log_apply_eq_zero_of_block`
-/

@[expose] public section

open Finset

namespace Matrix

variable {n A : Type*} [Fintype n] [DecidableEq n] [CommRing A]

/-- The matrices whose entry `(i, j)` lies in the ideal `J i j`. -/
def idealFamilySubalgebra (J : n → n → Ideal A) (hrefl : ∀ i, J i i = ⊤)
    (hmul : ∀ i j k, J i j * J j k ≤ J i k) : Subalgebra A (Matrix n n A) where
  carrier := {M | ∀ i j, M i j ∈ J i j}
  zero_mem' i j := zero_mem _
  add_mem' hM hN i j := add_mem (hM i j) (hN i j)
  algebraMap_mem' a i j := by
    rw [algebraMap_matrix_apply]
    split_ifs with h
    · rw [h, hrefl]
      exact Submodule.mem_top
    · exact zero_mem _
  one_mem' i j := by
    rw [Matrix.one_apply]
    split_ifs with h
    · rw [h, hrefl]
      exact Submodule.mem_top
    · exact zero_mem _
  mul_mem' hM hN i k := sum_mem fun j _ ↦ hmul i j k (Ideal.mul_mem_mul (hM i j) (hN j k))

lemma mem_idealFamilySubalgebra {J : n → n → Ideal A} {hrefl : ∀ i, J i i = ⊤}
    {hmul : ∀ i j k, J i j * J j k ≤ J i k} {M : Matrix n n A} :
    M ∈ idealFamilySubalgebra J hrefl hmul ↔ ∀ i j, M i j ∈ J i j := by rfl

/-- Rational multiples stay in the subalgebra of a family of ideals. -/
lemma rat_smul_mem_idealFamilySubalgebra [Algebra ℚ A] {J : n → n → Ideal A}
    {hrefl : ∀ i, J i i = ⊤} {hmul : ∀ i j k, J i j * J j k ≤ J i k} {M : Matrix n n A}
    (hM : M ∈ idealFamilySubalgebra J hrefl hmul) (q : ℚ) :
    q • M ∈ idealFamilySubalgebra J hrefl hmul := fun i j ↦ by
  rw [Matrix.smul_apply, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hM i j)

/-- The exponential stays in the subalgebra of a family of ideals. -/
theorem exp_mem_idealFamilySubalgebra [Algebra ℚ A] {J : n → n → Ideal A}
    {hrefl : ∀ i, J i i = ⊤} {hmul : ∀ i j k, J i j * J j k ≤ J i k} {M : Matrix n n A}
    (hM : M ∈ idealFamilySubalgebra J hrefl hmul) :
    IsNilpotent.exp M ∈ idealFamilySubalgebra J hrefl hmul :=
  sum_mem fun k _ ↦ rat_smul_mem_idealFamilySubalgebra (pow_mem hM k) _

/-- The logarithm stays in the subalgebra of a family of ideals. -/
theorem log_mem_idealFamilySubalgebra [Algebra ℚ A] {J : n → n → Ideal A}
    {hrefl : ∀ i, J i i = ⊤} {hmul : ∀ i j k, J i j * J j k ≤ J i k} {M : Matrix n n A}
    (hM : M ∈ idealFamilySubalgebra J hrefl hmul) :
    IsNilpotent.log M ∈ idealFamilySubalgebra J hrefl hmul := by
  rw [IsNilpotent.log_def]
  exact sum_mem fun k _ ↦
    rat_smul_mem_idealFamilySubalgebra (pow_mem (sub_mem hM (one_mem _)) k) _

/-- The logarithm of a block diagonal matrix is block diagonal. -/
theorem log_apply_eq_zero_of_block [Algebra ℚ A] {κ : Type*} (c : n → κ)
    {M : Matrix n n A} (h : ∀ i j, c i ≠ c j → M i j = 0) {i j : n} (hij : c i ≠ c j) :
    IsNilpotent.log M i j = 0 := by
  classical
  have hmul (i j k : n) : (if c i = c j then (⊤ : Ideal A) else ⊥) *
      (if c j = c k then ⊤ else ⊥) ≤ if c i = c k then ⊤ else ⊥ := by
    by_cases h₁ : c i = c j
    swap
    · simp [h₁]
    by_cases h₂ : c j = c k
    swap
    · simp [h₂]
    simp [h₁, h₂]
  have hM : M ∈ idealFamilySubalgebra (fun i j ↦ if c i = c j then ⊤ else ⊥)
      (fun _ ↦ ite_eq_left rfl) hmul := fun i j ↦ by
    dsimp only
    split_ifs with h'
    · exact Submodule.mem_top
    · rw [h i j h']
      exact zero_mem _
  have := log_mem_idealFamilySubalgebra hM i j
  rwa [ite_eq_right hij, Ideal.mem_bot] at this

end Matrix
