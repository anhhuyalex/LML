/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jordan–Wigner representation of fermions

For a finite linearly ordered set `ι` of modes, the occupation states are the finite sets
`S : Finset ι`, and the creation operator of the mode `i` sends the state `S` to `insert i S` with
the sign `(-1) ^ #{j ∈ S | j < i}`, and to `0` if `i` is already occupied. The annihilation operator
is its transpose. These matrices satisfy the canonical anticommutation relations over any
commutative ring.

Tau Ceti's `TauCeti.TemperleyLieb.annihilation` and `creation` are the same relations inside the
Clifford algebra; the matrices here give their action on states, which transfer matrices need.

## Main definitions

* `Matrix.fermionCreation R i`: the creation operator of the mode `i`.

## Main results

* `Matrix.fermionCreation_mul_add_mul_swap`: creation operators anticommute.
* `Matrix.fermionCreation_transpose_mul_add_mul_swap`: `c_i c†_j + c†_j c_i = δ_ij`.
* `Matrix.diagonal_pow_card_mul_fermionCreation`: a weight `t ^ N` in the number of fermions.

## References

* P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Physik 47 (1928), 631–651.
* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
-/

public section

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (R : Type*) [CommRing R]

/-- The creation operator of the fermion mode `i` on the occupation states `Finset ι`. -/
def fermionCreation (i : ι) : Matrix (Finset ι) (Finset ι) R :=
  of fun T S ↦ if i ∉ S ∧ T = insert i S then (-1) ^ #{j ∈ S | j < i} else 0

variable {R}

omit [Fintype ι] in
theorem fermionCreation_apply (i : ι) (T S : Finset ι) :
    fermionCreation R i T S =
      if i ∉ S ∧ T = insert i S then (-1) ^ #{j ∈ S | j < i} else 0 := by
  rw [fermionCreation, of_apply]

/-- Creation on a basis state. -/
theorem fermionCreation_mulVec_single (i : ι) (S : Finset ι) :
    fermionCreation R i *ᵥ Pi.single S 1 =
      if i ∈ S then 0 else (-1 : R) ^ #{j ∈ S | j < i} • Pi.single (insert i S) 1 := by
  ext T
  rw [mulVec_single_one, col_apply, fermionCreation_apply]
  split_ifs with h h' h' <;> simp_all

/-- Annihilation, the transpose of creation, on a basis state. -/
theorem fermionCreation_transpose_mulVec_single (i : ι) (S : Finset ι) :
    (fermionCreation R i)ᵀ *ᵥ Pi.single S 1 =
      if i ∈ S then (-1 : R) ^ #{j ∈ S | j < i} • Pi.single (S.erase i) 1 else 0 := by
  have hfilter : ({j ∈ S.erase i | j < i} : Finset ι) = {j ∈ S | j < i} := by
    rw [filter_erase, erase_eq_of_notMem (by simp)]
  ext T
  rw [mulVec_single_one, col_apply, transpose_apply, fermionCreation_apply]
  have hiff : (i ∉ T ∧ S = insert i T) ↔ i ∈ S ∧ T = S.erase i := by
    constructor
    · rintro ⟨hT, rfl⟩
      exact ⟨mem_insert_self _ _, (erase_insert hT).symm⟩
    · rintro ⟨hS, rfl⟩
      exact ⟨notMem_erase _ _, (insert_erase hS).symm⟩
  by_cases h : i ∈ S ∧ T = S.erase i
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h.1, h.2, hfilter]
    simp
  · rw [ite_eq_right (mt hiff.1 h)]
    split_ifs with hS
    · simp [Pi.single_eq_of_ne fun hT ↦ h ⟨hS, hT⟩]
    · rfl

omit [Fintype ι] in
private lemma neg_one_pow_card_filter_insert {i j : ι} {S : Finset ι} (hj : j ∉ S) :
    (-1 : R) ^ #{k ∈ insert j S | k < i} =
      (if j < i then -1 else 1) * (-1) ^ #{k ∈ S | k < i} := by
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp [hj]), pow_succ']
  · rw [one_mul]

omit [Fintype ι] in
private lemma neg_one_pow_card_filter_erase {i j : ι} {S : Finset ι} (hj : j ∈ S) :
    (-1 : R) ^ #{k ∈ S.erase j | k < i} =
      (if j < i then -1 else 1) * (-1) ^ #{k ∈ S | k < i} := by
  have h := neg_one_pow_card_filter_insert (R := R) (i := i) (notMem_erase j S)
  rw [insert_erase hj] at h
  rw [h]
  split_ifs <;> simp

omit [Fintype ι] in
private lemma ite_lt_add_ite_lt {i j : ι} (h : i ≠ j) :
    (if j < i then (-1 : R) else 1) + (if i < j then -1 else 1) = 0 := by
  rcases h.lt_or_gt with h | h <;> simp [h, h.asymm]

/-- **Creation operators anticommute.** -/
theorem fermionCreation_mul_add_mul_swap (i j : ι) :
    fermionCreation R i * fermionCreation R j + fermionCreation R j * fermionCreation R i = 0 := by
  refine ext_of_mulVec_single fun S ↦ ?_
  rw [add_mulVec, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rcases eq_or_ne i j with rfl | hij
  · by_cases hi : i ∈ S <;>
      simp [-mulVec_single, fermionCreation_mulVec_single, hi, mulVec_smul]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S <;>
      simp [-mulVec_single, fermionCreation_mulVec_single, hi, hj, mulVec_smul, hij]
  by_cases hj : j ∈ S
  · simp [-mulVec_single, fermionCreation_mulVec_single, hi, hj, mulVec_smul, hij.symm]
  simp only [fermionCreation_mulVec_single, hi, hj, mem_insert, hij, hij.symm, or_self,
    ↓reduceIte, mulVec_smul, smul_smul, neg_one_pow_card_filter_insert hi,
    neg_one_pow_card_filter_insert hj, insert_comm j i, ← add_smul]
  refine (congrArg (· • _) ?_).trans (zero_smul R _)
  linear_combination ((-1 : R) ^ #{k ∈ S | k < i} * (-1) ^ #{k ∈ S | k < j}) *
    ite_lt_add_ite_lt (R := R) hij

/-- **The canonical anticommutation relation** between annihilation and creation. -/
theorem fermionCreation_transpose_mul_add_mul_swap (i j : ι) :
    (fermionCreation R i)ᵀ * fermionCreation R j +
      fermionCreation R j * (fermionCreation R i)ᵀ = if i = j then 1 else 0 := by
  refine ext_of_mulVec_single fun S ↦ ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl, one_mulVec]
    have hsq : ((-1 : R) ^ #{k ∈ S | k < i}) * (-1) ^ #{k ∈ S | k < i} = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    by_cases hi : i ∈ S
    · have h := neg_one_pow_card_filter_erase (R := R) (i := i) hi
      rw [ite_eq_right (lt_irrefl i), one_mul] at h
      simp [-mulVec_single, fermionCreation_mulVec_single,
        fermionCreation_transpose_mulVec_single, hi, mulVec_smul, smul_smul, h, hsq,
          insert_erase hi]
    · have h := neg_one_pow_card_filter_insert (R := R) (i := i) hi
      rw [ite_eq_right (lt_irrefl i), one_mul] at h
      simp [-mulVec_single, fermionCreation_mulVec_single,
        fermionCreation_transpose_mulVec_single, hi, mulVec_smul, smul_smul, h, hsq,
          erase_insert hi]
  rw [ite_eq_right hij, zero_mulVec]
  by_cases hi : i ∈ S
  swap
  · by_cases hj : j ∈ S <;>
      simp [-mulVec_single, fermionCreation_mulVec_single,
        fermionCreation_transpose_mulVec_single, hi, hj,
        mulVec_smul, hij]
  by_cases hj : j ∈ S
  · simp [-mulVec_single, fermionCreation_mulVec_single,
      fermionCreation_transpose_mulVec_single, hi, hj,
      mulVec_smul, hij.symm]
  have hcomm : (insert j S).erase i = insert j (S.erase i) := erase_insert_of_ne hij.symm
  simp only [fermionCreation_mulVec_single, fermionCreation_transpose_mulVec_single, hi, hj,
    mem_insert, mem_erase, hij, and_false, or_true, ↓reduceIte, mulVec_smul, smul_smul,
    neg_one_pow_card_filter_insert hj, neg_one_pow_card_filter_erase hi, hcomm, ← add_smul]
  refine (congrArg (· • _) ?_).trans (zero_smul R _)
  linear_combination ((-1 : R) ^ #{k ∈ S | k < i} * (-1) ^ #{k ∈ S | k < j}) *
    ite_lt_add_ite_lt (R := R) hij

/-- A weight `t ^ N`, `N` the number of fermions, multiplies a creation operator by `t` as it moves
through it. -/
theorem diagonal_pow_card_mul_fermionCreation (t : R) (i : ι) :
    diagonal (fun S : Finset ι ↦ t ^ #S) * fermionCreation R i =
      t • (fermionCreation R i * diagonal fun S : Finset ι ↦ t ^ #S) := by
  ext T S
  simp only [diagonal_mul, Matrix.smul_apply, mul_diagonal, fermionCreation_apply, smul_eq_mul]
  split_ifs with h
  · rw [h.2, card_insert_of_notMem h.1, pow_succ']
    ring
  · simp

end Matrix
