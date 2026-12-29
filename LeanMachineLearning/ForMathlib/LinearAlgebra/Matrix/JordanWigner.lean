/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import LeanMachineLearning.ForMathlib.Data.Finset.SymmDiffSingleton
public import Mathlib.Order.Cover
public import Mathlib.Order.Max
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Basic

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
* `Matrix.fermionCreation_sub_mul_add_mulVec_single`: a bond between consecutive modes as a
  fermion bilinear.
* `Matrix.linearCombination_fermionCreation_add_transpose_mul_self`: the Clifford relation
  `(c†(u) + c(w))² = u ⬝ᵥ w` for arbitrary modes `u`, `w`.
* `Matrix.diagonal_pow_card_mul_fermionCreation`: a weight `t ^ N` in the number of fermions.
* `Matrix.dotProduct_prod_fermionBond_mulVec`: the flip of the two ends of a chain, conjugated by
  such a weight, as a product of `2 N` linear combinations of modes.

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

/-- The Majorana operator `c†ᵢ + cᵢ` flips the occupation of the mode `i`. -/
theorem fermionCreation_add_transpose_mulVec_single (i : ι) (S : Finset ι) :
    (fermionCreation R i + (fermionCreation R i)ᵀ) *ᵥ Pi.single S 1 =
      (-1 : R) ^ #{k ∈ S | k < i} • Pi.single (symmDiff S {i}) 1 := by
  rw [add_mulVec, fermionCreation_mulVec_single, fermionCreation_transpose_mulVec_single]
  rw [symmDiff_singleton]
  split_ifs <;> simp [-mulVec_single]

/-- The other Majorana operator `c†ᵢ - cᵢ` flips the occupation of the mode `i`, with an extra sign
if the mode is occupied. -/
theorem fermionCreation_sub_transpose_mulVec_single (i : ι) (S : Finset ι) :
    (fermionCreation R i - (fermionCreation R i)ᵀ) *ᵥ Pi.single S 1 =
      ((if i ∈ S then -1 else 1) * (-1 : R) ^ #{k ∈ S | k < i}) •
        Pi.single (symmDiff S {i}) 1 := by
  rw [sub_mulVec, fermionCreation_mulVec_single, fermionCreation_transpose_mulVec_single]
  rw [symmDiff_singleton]
  split_ifs <;> simp [-mulVec_single]

/-- **A nearest-neighbour bond as a fermion bilinear**: for consecutive modes `i ⋖ j`, the operator
`(c†ᵢ - cᵢ) (c†ⱼ + cⱼ)` flips both occupations, without any sign. -/
theorem fermionCreation_sub_mul_add_mulVec_single {i j : ι} (h : i ⋖ j) (S : Finset ι) :
    ((fermionCreation R i - (fermionCreation R i)ᵀ) *
        (fermionCreation R j + (fermionCreation R j)ᵀ)) *ᵥ Pi.single S 1 =
      Pi.single (symmDiff S {i, j}) 1 := by
  have hmem : i ∈ symmDiff S {j} ↔ i ∈ S := by simp [mem_symmDiff, h.lt.ne]
  have hlt : {k ∈ symmDiff S {j} | k < i} = {k ∈ S | k < i} := by
    ext k
    simp only [mem_filter, mem_symmDiff, mem_singleton]
    exact and_congr_left fun hk ↦ by simp [(hk.trans h.lt).ne]
  -- the sign of `j` counts the modes below `j`, which are those below `i` and possibly `i`
  have hj : {k ∈ S | k < j} = {k ∈ S | k < i} ∪ {k ∈ S | k = i} := by
    rw [← filter_or]
    refine filter_congr fun k _ ↦ ⟨fun hk ↦ ?_, ?_⟩
    · exact (lt_or_ge k i).imp_right fun hik ↦
        hik.eq_or_lt.elim Eq.symm fun hik' ↦ (h.2 hik' hk).elim
    · rintro (hk | rfl)
      exacts [hk.trans h.lt, h.lt]
  have hsign : (-1 : R) ^ #{k ∈ S | k < j} =
      (if i ∈ S then -1 else 1) * (-1) ^ #{k ∈ S | k < i} := by
    rw [hj, card_union_of_disjoint (disjoint_filter.2 fun k _ hk hki ↦ hk.ne hki), pow_add,
      mul_comm, filter_eq']
    split_ifs <;> simp
  have hflip : symmDiff (symmDiff S {j}) {i} = symmDiff S {i, j} := by
    rw [symmDiff_assoc]
    refine congrArg (symmDiff S) ?_
    ext k
    have := h.lt.ne
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [mem_symmDiff]
  have hone : ∀ x : R, x = (-1) ^ #{k ∈ S | k < i} → ∀ e : R, (e = 1 ∨ e = -1) →
      e * x * (e * x) = 1 := by
    rintro x rfl e he
    have hsq : (-1 : R) ^ #{k ∈ S | k < i} * (-1) ^ #{k ∈ S | k < i} = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rcases he with rfl | rfl
    · simpa using hsq
    · simpa using hsq
  rw [← mulVec_mulVec, fermionCreation_add_transpose_mulVec_single, mulVec_smul,
    fermionCreation_sub_transpose_mulVec_single, smul_smul, hflip, hlt, hsign]
  simp only [hmem]
  rw [hone _ rfl _ (by split_ifs <;> simp), one_smul]

/-- **The bond closing a periodic chain**: if `i` is the first mode and `j` the last one, then
`(c†ⱼ - cⱼ) (c†ᵢ + cᵢ)` flips both occupations with the sign `-(-1) ^ #S`. So on the states with an
even number of fermions it is an ordinary bond with an antiperiodic sign. -/
theorem fermionCreation_sub_mul_add_mulVec_single_of_isBot_of_isTop {i j : ι} (hi : IsBot i)
    (hj : IsTop j) (hij : i ≠ j) (S : Finset ι) :
    ((fermionCreation R j - (fermionCreation R j)ᵀ) *
        (fermionCreation R i + (fermionCreation R i)ᵀ)) *ᵥ Pi.single S 1 =
      (-(-1 : R) ^ #S) • Pi.single (symmDiff S {j, i}) 1 := by
  have h0 : {k ∈ S | k < i} = ∅ := filter_eq_empty_iff.2 fun k _ ↦ (hi k).not_gt
  set T := symmDiff S {i} with hT
  have hbelow : {k ∈ T | k < j} = T.erase j := by
    ext k
    rw [mem_filter, mem_erase, and_comm]
    exact and_congr_left fun _ ↦ ⟨ne_of_lt, fun h ↦ (hj k).lt_of_ne h⟩
  -- the sign of `j` in `T` counts all the other fermions
  have hsign : (if j ∈ T then (-1 : R) else 1) * (-1) ^ #{k ∈ T | k < j} = (-1) ^ #T := by
    rw [hbelow]
    split_ifs with h
    · rw [← card_erase_add_one h, pow_succ']
    · rw [erase_eq_of_notMem h, one_mul]
  have hcard : (-1 : R) ^ #T = -(-1) ^ #S := by
    rw [hT, symmDiff_singleton]
    split_ifs with h
    · rw [← card_erase_add_one h, pow_succ, mul_neg_one, neg_neg]
    · rw [card_insert_of_notMem h, pow_succ, mul_neg_one]
  have hflip : symmDiff T {j} = symmDiff S {j, i} := by
    rw [hT, symmDiff_assoc]
    refine congrArg (symmDiff S) ?_
    ext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [mem_symmDiff]
  rw [← mulVec_mulVec, fermionCreation_add_transpose_mulVec_single, h0, card_empty, pow_zero,
    one_smul, ← hT, fermionCreation_sub_transpose_mulVec_single, hsign, hcard, hflip]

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

/-! ### Strings of bonds

The product of the bonds along a chain of consecutive modes flips only its two ends. This writes the
two-point function of spins at distance `N` as an expectation of `2 N` fermion operators. -/

section String

open scoped symmDiff

variable {K : Type*} [Field K] {t : K}

/-- A bond conjugated by the weight `t ^ N` in the number of fermions flips the two occupations,
with the ratio of the weights. -/
private lemma weighted_bond_mulVec_single (ht : t ≠ 0) {i j : ι} (h : i ⋖ j) (S : Finset ι) :
    ((t⁻¹ • fermionCreation K i - t • (fermionCreation K i)ᵀ) *
        (t⁻¹ • fermionCreation K j + t • (fermionCreation K j)ᵀ)) *ᵥ Pi.single S 1 =
      (t ^ #S / t ^ #(S ∆ {i, j})) • Pi.single (S ∆ {i, j}) 1 := by
  set H : Matrix (Finset ι) (Finset ι) K := diagonal fun S ↦ t ^ #S with hH
  set G : Matrix (Finset ι) (Finset ι) K := diagonal fun S ↦ (t ^ #S)⁻¹ with hG
  have hHG : H * G = 1 := by
    rw [hH, hG, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun S ↦ mul_inv_cancel₀ (pow_ne_zero _ ht))
  have hc (k : ι) : G * fermionCreation K k * H = t⁻¹ • fermionCreation K k := by
    rw [mul_assoc, hH, hG]
    ext T U
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, fermionCreation_apply, smul_eq_mul]
    split_ifs with hU
    · rw [hU.2, card_insert_of_notMem hU.1, pow_succ]
      field_simp
    · simp
  have ha (k : ι) : G * (fermionCreation K k)ᵀ * H = t • (fermionCreation K k)ᵀ := by
    rw [mul_assoc, hH, hG]
    ext T U
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply,
      fermionCreation_apply, smul_eq_mul]
    split_ifs with hT
    · rw [hT.2, card_insert_of_notMem hT.1, pow_succ]
      field_simp
    · simp
  have hfac : (t⁻¹ • fermionCreation K i - t • (fermionCreation K i)ᵀ) *
        (t⁻¹ • fermionCreation K j + t • (fermionCreation K j)ᵀ) =
      G * ((fermionCreation K i - (fermionCreation K i)ᵀ) *
        (fermionCreation K j + (fermionCreation K j)ᵀ)) * H := by
    rw [← hc, ← ha, ← hc, ← ha, ← sub_mul, ← mul_sub, ← add_mul, ← mul_add]
    simp only [mul_assoc]
    rw [← mul_assoc H G, hHG, one_mul]
  have hHS : H *ᵥ Pi.single S 1 = t ^ #S • Pi.single S 1 := by
    rw [hH, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hfac, ← mulVec_mulVec, ← mulVec_mulVec, hHS, mulVec_smul,
    fermionCreation_sub_mul_add_mulVec_single h, mulVec_smul, hG, diagonal_mulVec_single, mul_one]
  funext T
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, div_eq_mul_inv]
  split_ifs <;> ring

/-- **A string of bonds** along consecutive modes `i 0 ⋖ i 1 ⋖ ⋯ ⋖ i N`, conjugated by the weight
`t ^ #S`, flips the occupations of the two ends only. -/
theorem prod_fermionBond_mulVec_single (ht : t ≠ 0) {N : ℕ} (i : Fin (N + 1) → ι)
    (h : ∀ k : Fin N, i k.castSucc ⋖ i k.succ) (S : Finset ι) :
    (List.ofFn fun k : Fin N ↦
        (t⁻¹ • fermionCreation K (i k.castSucc) - t • (fermionCreation K (i k.castSucc))ᵀ) *
          (t⁻¹ • fermionCreation K (i k.succ) + t • (fermionCreation K (i k.succ))ᵀ)).prod *ᵥ
        Pi.single S 1 =
      (t ^ #S / t ^ #(S ∆ ({i 0} ∆ {i (Fin.last N)}))) •
        Pi.single (S ∆ ({i 0} ∆ {i (Fin.last N)})) 1 := by
  induction N with
  | zero =>
    have h0 : S ∆ ({i 0} ∆ {i (Fin.last 0)}) = S := by
      rw [Fin.last_zero, symmDiff_self, symmDiff_bot]
    rw [h0, div_self (pow_ne_zero _ ht), one_smul, List.ofFn_zero, List.prod_nil, one_mulVec]
  | succ N ih =>
    have hstep := ih (fun k ↦ i k.succ) fun k ↦ by simpa only [Fin.succ_castSucc] using h k.succ
    simp only [Fin.succ_castSucc, Fin.succ_last] at hstep
    have h01 : i 0 ⋖ i 1 := by simpa using h 0
    have hpair : ({i 0, i 1} : Finset ι) = {i 0} ∆ {i 1} := by
      rw [symmDiff_comm, symmDiff_singleton, ite_eq_right (mt mem_singleton.1 h01.lt.ne)]
    have hset : (S ∆ ({i 1} ∆ {i (Fin.last (N + 1))})) ∆ {i 0, i 1} =
        S ∆ ({i 0} ∆ {i (Fin.last (N + 1))}) := by
      rw [hpair, symmDiff_assoc, symmDiff_comm ({i 1} ∆ _), symmDiff_assoc ({i 0} : Finset ι),
        symmDiff_symmDiff_cancel_left]
    rw [List.ofFn_succ, List.prod_cons, ← mulVec_mulVec]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    simp only [Fin.succ_zero_eq_one] at hstep
    rw [hstep, mulVec_smul, weighted_bond_mulVec_single ht h01, smul_smul, hset,
      div_mul_div_cancel₀ (pow_ne_zero _ ht)]

/-- **The two-point function as a matrix element of a string**: the flip of the two ends of a chain,
conjugated by the weight `t ^ #S`, is the product of its `2 N` fermion operators. -/
theorem dotProduct_prod_fermionBond_mulVec (ht : t ≠ 0) {N : ℕ} (i : Fin (N + 1) → ι)
    (h : ∀ k : Fin N, i k.castSucc ⋖ i k.succ) (v : Finset ι → K) :
    let B : Finset ι := {i 0} ∆ {i (Fin.last N)}
    v ⬝ᵥ ((List.ofFn fun k : Fin N ↦
        (t⁻¹ • fermionCreation K (i k.castSucc) - t • (fermionCreation K (i k.castSucc))ᵀ) *
          (t⁻¹ • fermionCreation K (i k.succ) + t • (fermionCreation K (i k.succ))ᵀ)).prod *ᵥ v) =
      ∑ S, t ^ #(B ∆ S) * v (B ∆ S) * ((t ^ #S)⁻¹ * v S) := by
  intro B
  set M := (List.ofFn fun k : Fin N ↦
    (t⁻¹ • fermionCreation K (i k.castSucc) - t • (fermionCreation K (i k.castSucc))ᵀ) *
      (t⁻¹ • fermionCreation K (i k.succ) + t • (fermionCreation K (i k.succ))ᵀ)).prod
  have hM (S T : Finset ι) : M T S = if T = S ∆ B then t ^ #S / t ^ #(S ∆ B) else 0 := by
    have hS : M *ᵥ Pi.single S 1 = (t ^ #S / t ^ #(S ∆ B)) • Pi.single (S ∆ B) 1 :=
      prod_fermionBond_mulVec_single ht i h S
    replace hS := congrFun hS T
    rw [mulVec_single_one, col_apply] at hS
    rw [hS, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hiff (S T : Finset ι) : T = S ∆ B ↔ S = B ∆ T := by
    constructor <;> rintro rfl
    · rw [symmDiff_comm S, symmDiff_symmDiff_cancel_left]
    · rw [symmDiff_comm B, symmDiff_symmDiff_cancel_right]
  refine sum_congr rfl fun T _ ↦ ?_
  have hBT : (B ∆ T) ∆ B = T := by rw [symmDiff_comm B, symmDiff_symmDiff_cancel_right]
  simp only [mulVec, dotProduct, hM, hiff, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    hBT, div_eq_mul_inv]
  ring

end String

/-! ### Linear combinations of modes -/

/-- A creation operator squares to zero. -/
theorem fermionCreation_mul_self (i : ι) : fermionCreation R i * fermionCreation R i = 0 := by
  refine ext_of_mulVec_single fun S ↦ ?_
  rw [zero_mulVec, ← mulVec_mulVec]
  by_cases hi : i ∈ S <;>
    simp [-mulVec_single, fermionCreation_mulVec_single, hi, mulVec_smul]

/-- The creation operator `∑ i, u i • c†ᵢ` of any mode `u` squares to zero. -/
theorem linearCombination_fermionCreation_mul_self (u : ι → R) :
    Fintype.linearCombination R (fermionCreation R) u *
      Fintype.linearCombination R (fermionCreation R) u = 0 := by
  simp only [Fintype.linearCombination_apply, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ ↦ x.swap) (fun x _ ↦ ?_) (fun x _ hx h ↦ hx ?_)
    (fun _ _ ↦ mem_univ _) (fun x _ ↦ x.swap_swap)
  · rw [Prod.fst_swap, Prod.snd_swap, mul_comm (u x.2), ← smul_add,
      fermionCreation_mul_add_mul_swap, smul_zero]
  · rw [show x.2 = x.1 from congrArg Prod.fst h, fermionCreation_mul_self, smul_zero]

/-- The creation operators of any two modes anticommute. -/
theorem linearCombination_fermionCreation_mul_add_mul_swap (u w : ι → R) :
    Fintype.linearCombination R (fermionCreation R) u *
        Fintype.linearCombination R (fermionCreation R) w +
      Fintype.linearCombination R (fermionCreation R) w *
        Fintype.linearCombination R (fermionCreation R) u = 0 := by
  have h := linearCombination_fermionCreation_mul_self (u + w)
  rw [map_add, add_mul, mul_add, mul_add, linearCombination_fermionCreation_mul_self,
    linearCombination_fermionCreation_mul_self, zero_add, add_zero] at h
  exact h

/-- **The canonical anticommutation relation** `{c(u), c†(w)} = u ⬝ᵥ w` for any two modes. -/
theorem linearCombination_fermionCreation_transpose_mul_add_mul_swap (u w : ι → R) :
    (Fintype.linearCombination R (fermionCreation R) u)ᵀ *
        Fintype.linearCombination R (fermionCreation R) w +
      Fintype.linearCombination R (fermionCreation R) w *
        (Fintype.linearCombination R (fermionCreation R) u)ᵀ = (u ⬝ᵥ w) • 1 := by
  simp only [Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul_sum,
    smul_mul_smul_comm, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun j i ↦ (w j * u i) • _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_comm (w _), ← Finset.sum_add_distrib, ← smul_add,
    fermionCreation_transpose_mul_add_mul_swap, smul_ite, smul_zero, Finset.sum_ite_eq, mem_univ,
    ↓reduceIte]

/-- **The Clifford relation**: `(c†(u) + c(w))² = u ⬝ᵥ w`, so that `(u, w) ↦ c†(u) + c(w)`
represents the Clifford algebra of the quadratic form `u ⬝ᵥ w`. -/
theorem linearCombination_fermionCreation_add_transpose_mul_self (u w : ι → R) :
    (Fintype.linearCombination R (fermionCreation R) u +
        (Fintype.linearCombination R (fermionCreation R) w)ᵀ) *
      (Fintype.linearCombination R (fermionCreation R) u +
        (Fintype.linearCombination R (fermionCreation R) w)ᵀ) = (u ⬝ᵥ w) • 1 := by
  rw [add_mul, mul_add, mul_add, ← transpose_mul, linearCombination_fermionCreation_mul_self,
    linearCombination_fermionCreation_mul_self, transpose_zero, zero_add, add_zero, add_comm,
    linearCombination_fermionCreation_transpose_mul_add_mul_swap, dotProduct_comm]

end Matrix
