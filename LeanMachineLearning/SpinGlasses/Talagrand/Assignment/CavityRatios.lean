/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.EmbeddingSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Cavity ratios of the assignment problem (Talagrand, Section 7.3)

For weights `a : ι → κ → R`, remaining rows `S` and remaining columns `T`, the embedding sum
`Z(S, T) = Z[a](S, T)` (`open scoped EmbeddingSum`) is Talagrand's partition function
`Z_{N,M}(A; B)` with `S = Aᶜ` and `T = Bᶜ`. The cavity method compares a system with the system
with one row or one column removed through the ratios

* `u(j) = Z(S, T - j) / Z(S, T)` (Talagrand's `u_{N,M}(j)`, (7.8)),
* `w(i) = Z(S - i, T) / Z(S, T)` (Talagrand's `w_{N,M}(i)`, (7.8)),

and, for a removed column `j₀` (Talagrand's `M`), the quantities `L(i)` and `R(j)` of (7.30) and
(7.31), written with the scoped notations `L[a](S, T, j₀, i)` and `R[a](S, T, j₀, j)`
(`open scoped SpinGlasses.Assignment`).

## Main statements

* `sum_embeddingSum_erase_div`: `∑_j u(j) = card T - card S` (7.26).
* `embeddingSum_erase_div_eq_inv`, `embeddingSum_erase_row_div_eq_inv`: (7.27), (7.28).
* `cavityL_eq_neg_div`, `cavityR_eq_neg_div`: (7.32), (7.33).
* `sum_cavityR`: `∑_{j ≠ j₀} R(j) = -u(j₀) + u(j₀)²` (7.36).
* `abs_cavityR_le_one`: `|R(j)| ≤ 1` for nonnegative weights (the book states `≤ 2`).
* `embeddingSum_erase_div_le_one`, `embeddingSum_erase_div_pos`,
  `embeddingSum_erase_row_div_pos`: `0 < u ≤ 1` and `0 < w` (7.8); `colRatio_mem_Icc` and
  `rowRatio_nonneg`: the same for a matrix with positive entries.
* `colRatio_comp_embedding`, `rowRatio_comp_embedding`: the ratios of a submatrix.
* `rowRatio_update_column`, `colRatio_update_row`, `colRatio_update_column_self`: the ratios after
  one column or one row is replaced.

## Implementation notes

The identities hold in any field, with Lean's convention `x / 0 = 0`; each one assumes only the
nonvanishing of the partition functions it divides by. The bounds hold in any linearly ordered
field. Talagrand's systems `(N, M)`, `(N - 1, M)` and `(N, M - 1)` are `(S, T)`, `(S - i, T)` and
`(S, T - j₀)`: no relabelling of `β` is needed because the weights `a` are fixed.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.3.
-/

@[expose] public section

open Finset
open scoped EmbeddingSum

namespace SpinGlasses.Assignment

/-- `L(i)` relative to the removed column `j₀` (Talagrand (7.30)). -/
scoped notation "L[" a "](" S ", " T ", " j₀ ", " i ")" =>
  (Z[a](S, T) * Z[a](Finset.erase S i, Finset.erase T j₀) -
    Z[a](Finset.erase S i, T) * Z[a](S, Finset.erase T j₀)) /
    Z[a](S, T) ^ 2

/-- `R(j)` relative to the removed column `j₀` (Talagrand (7.31)). -/
scoped notation "R[" a "](" S ", " T ", " j₀ ", " j ")" =>
  (Z[a](S, T) * Z[a](S, Finset.erase (Finset.erase T j₀) j) -
    Z[a](S, Finset.erase T j) * Z[a](S, Finset.erase T j₀)) /
    Z[a](S, T) ^ 2

/-- Column cavity ratio `u(j) = Z(S, T - j) / Z(S, T)` (Talagrand (7.8)). -/
scoped notation "colRatio[" a "](" S ", " T ", " j ")" =>
  (Z[a](S, Finset.erase T j) / Z[a](S, T))

/-- Row cavity ratio `w(i) = Z(S - i, T) / Z(S, T)` (Talagrand (7.8)). -/
scoped notation "rowRatio[" a "](" S ", " T ", " i ")" =>
  (Z[a](Finset.erase S i, T) / Z[a](S, T))

end SpinGlasses.Assignment

open scoped SpinGlasses.Assignment

namespace SpinGlasses

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]

section Field

variable [Field R] (a : ι → κ → R) {S : Finset ι} {T : Finset κ} {i : ι} {j₀ j₁ : κ}

omit [DecidableEq ι] in
/-- **Talagrand, Lemma 7.3.3 (7.26).** The column ratios `u(j) = Z(S, T - j) / Z(S, T)` sum to
`card T - card S`. -/
theorem sum_embeddingSum_erase_div (hZ : Z[a](S, T) ≠ 0) :
    ∑ j ∈ T, Z[a](S, T.erase j) / Z[a](S, T) = ((#T - #S : ℕ) : R) := by
  rw [← Finset.sum_div, Finset.sum_embeddingSum_erase, nsmul_eq_mul,
    mul_div_cancel_right₀ _ hZ]

/-- **Talagrand (7.29).** Expanding along the column `j₀`:
`Z(S, T) = Z(S, T - j₀) (1 + ∑_{k ∈ S} a k j₀ w'(k))` with `w'` the row ratios of `(S, T - j₀)`. -/
theorem embeddingSum_eq_mul_one_add (hj : j₀ ∈ T) (hZ : Z[a](S, T.erase j₀) ≠ 0) :
    Z[a](S, T) = Z[a](S, T.erase j₀) *
      (1 + ∑ k ∈ S, a k j₀ * (Z[a](S.erase k, T.erase j₀) / Z[a](S, T.erase j₀))) := by
  rw [Finset.embeddingSum_eq_erase_add_sum_mul a hj, mul_add, mul_one, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [mul_left_comm, mul_div_cancel₀ _ hZ]

/-- **Talagrand, Lemma 7.3.4 (7.27).** `u(j₀) = 1 / (1 + ∑_{k ∈ S} a k j₀ w'(k))`, where
`w'(k) = Z(S - k, T - j₀) / Z(S, T - j₀)` are the row ratios of the system without `j₀`. -/
theorem embeddingSum_erase_div_eq_inv (hj : j₀ ∈ T) (hZ : Z[a](S, T.erase j₀) ≠ 0) :
    Z[a](S, T.erase j₀) / Z[a](S, T) =
      (1 + ∑ k ∈ S, a k j₀ * (Z[a](S.erase k, T.erase j₀) / Z[a](S, T.erase j₀)))⁻¹ := by
  rw [embeddingSum_eq_mul_one_add a hj hZ, div_mul_cancel_left₀ hZ]

/-- Expanding along the row `i`: `Z(S, T) = Z(S - i, T) ∑_{l ∈ T} a i l u'(l)` with `u'` the
column ratios of `(S - i, T)`. -/
theorem embeddingSum_eq_mul_sum (hi : i ∈ S) (hZ : Z[a](S.erase i, T) ≠ 0) :
    Z[a](S, T) = Z[a](S.erase i, T) *
      ∑ l ∈ T, a i l * (Z[a](S.erase i, T.erase l) / Z[a](S.erase i, T)) := by
  rw [Finset.embeddingSum_eq_sum_mul_erase a hi, mul_sum]
  exact sum_congr rfl fun l _ => by rw [mul_left_comm, mul_div_cancel₀ _ hZ]

/-- **Talagrand, Lemma 7.3.4 (7.28).** `w(i) = 1 / ∑_{l ∈ T} a i l u'(l)`, where
`u'(l) = Z(S - i, T - l) / Z(S - i, T)` are the column ratios of the system without `i`. -/
theorem embeddingSum_erase_row_div_eq_inv (hi : i ∈ S) (hZ : Z[a](S.erase i, T) ≠ 0) :
    Z[a](S.erase i, T) / Z[a](S, T) =
      (∑ l ∈ T, a i l * (Z[a](S.erase i, T.erase l) / Z[a](S.erase i, T)))⁻¹ := by
  rw [embeddingSum_eq_mul_sum a hi hZ, div_mul_cancel_left₀ hZ]

/-- `L(i) = u(j₀) (w'(i) - w(i))`: `L` compares the row ratio `w'(i)` of the system without the
column `j₀` with the row ratio `w(i)` of the full system (proof of Talagrand's Theorem 7.4.7). -/
theorem cavityL_eq_mul_sub (hZ : Z[a](S, T.erase j₀) ≠ 0) :
    L[a](S, T, j₀, i) = Z[a](S, T.erase j₀) / Z[a](S, T) *
      (Z[a](S.erase i, T.erase j₀) / Z[a](S, T.erase j₀) - Z[a](S.erase i, T) / Z[a](S, T)) := by
  generalize Z[a](S, T) = z
  generalize Z[a](S, T.erase j₀) = z' at hZ ⊢
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · field_simp

omit [DecidableEq ι] in
/-- `R(j) = u(j₀) (u'(j) - u(j))`, with `u'` the column ratios of the system without `j₀`. -/
theorem cavityR_eq_mul_sub (hZ : Z[a](S, T.erase j₀) ≠ 0) (j : κ) :
    R[a](S, T, j₀, j) = Z[a](S, T.erase j₀) / Z[a](S, T) *
      (Z[a](S, (T.erase j₀).erase j) / Z[a](S, T.erase j₀) - Z[a](S, T.erase j) / Z[a](S, T)) := by
  generalize Z[a](S, T) = z
  generalize Z[a](S, T.erase j₀) = z' at hZ ⊢
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · field_simp

/-- **Talagrand, Lemma 7.3.5 (7.32).** `L(i)` for the full system in terms of `R` and `u` for
the system without the row `i`. Only `Z(S - i, T) ≠ 0` is needed. -/
theorem cavityL_eq_neg_div (hi : i ∈ S) (hj : j₀ ∈ T) (hP : Z[a](S.erase i, T) ≠ 0) :
    L[a](S, T, j₀, i) =
      -((∑ l ∈ T.erase j₀, a i l * R[a](S.erase i, T, j₀, l)) -
          a i j₀ * (Z[a](S.erase i, T.erase j₀) / Z[a](S.erase i, T)) ^ 2) /
        (∑ l ∈ T, a i l * (Z[a](S.erase i, T.erase l) / Z[a](S.erase i, T))) ^ 2 := by
  have hZ := Finset.embeddingSum_eq_sum_mul_erase a hi (T := T)
  have hZ' := Finset.embeddingSum_eq_sum_mul_erase a hi (T := T.erase j₀)
  rw [← Finset.add_sum_erase _ _ hj] at hZ
  have hR : ∑ l ∈ T.erase j₀, a i l * R[a](S.erase i, T, j₀, l) =
      (Z[a](S.erase i, T) * Z[a](S, T.erase j₀) - Z[a](S.erase i, T.erase j₀) *
        ∑ l ∈ T.erase j₀, a i l * Z[a](S.erase i, T.erase l)) / Z[a](S.erase i, T) ^ 2 := by
    simp only [hZ', mul_sum, ← sum_sub_distrib, Finset.sum_div]
    refine sum_congr rfl fun l _ => by ring
  have hU : ∑ l ∈ T, a i l * (Z[a](S.erase i, T.erase l) / Z[a](S.erase i, T)) =
      Z[a](S, T) / Z[a](S.erase i, T) := by
    rw [Finset.embeddingSum_eq_sum_mul_erase a hi, Finset.sum_div]
    exact sum_congr rfl fun l _ => by ring
  rw [hR, hU]
  rw [hZ]
  generalize Z[a](S.erase i, T) = p at hP ⊢
  generalize Z[a](S.erase i, T.erase j₀) = p'
  generalize Z[a](S, T.erase j₀) = z'
  generalize ∑ l ∈ T.erase j₀, a i l * Z[a](S.erase i, T.erase l) = A
  rcases eq_or_ne (a i j₀ * p' + A) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- **Talagrand, Lemma 7.3.5 (7.33).** `R(j₁)` for the full system in terms of `L` and `w` for
the system without the column `j₀` (relative to the removed column `j₁`). -/
theorem cavityR_eq_neg_div (hj₀ : j₀ ∈ T) (hj₁ : j₁ ∈ T.erase j₀)
    (hZ : Z[a](S, T.erase j₀) ≠ 0) :
    R[a](S, T, j₀, j₁) =
      -(∑ k ∈ S, a k j₀ * L[a](S, T.erase j₀, j₁, k)) /
        (1 + ∑ k ∈ S, a k j₀ * (Z[a](S.erase k, T.erase j₀) / Z[a](S, T.erase j₀))) ^ 2 := by
  have hj₀' : j₀ ∈ T.erase j₁ := mem_erase.2 ⟨(ne_of_mem_erase hj₁).symm, hj₀⟩
  have h₁ := Finset.embeddingSum_eq_erase_add_sum_mul a (S := S) hj₀'
  rw [erase_right_comm] at h₁
  have hL : ∑ k ∈ S, a k j₀ * L[a](S, T.erase j₀, j₁, k) =
      (Z[a](S, T.erase j₀) * ∑ k ∈ S, a k j₀ * Z[a](S.erase k, (T.erase j₀).erase j₁) -
        Z[a](S, (T.erase j₀).erase j₁) * ∑ k ∈ S, a k j₀ * Z[a](S.erase k, T.erase j₀)) /
        Z[a](S, T.erase j₀) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, Finset.sum_div]
    refine sum_congr rfl fun k _ => by ring
  have hW : 1 + ∑ k ∈ S, a k j₀ * (Z[a](S.erase k, T.erase j₀) / Z[a](S, T.erase j₀)) =
      Z[a](S, T) / Z[a](S, T.erase j₀) := by
    rw [embeddingSum_eq_mul_one_add a hj₀ hZ, mul_div_cancel_left₀ _ hZ]
  rw [hL, hW, h₁, Finset.embeddingSum_eq_erase_add_sum_mul a hj₀]
  generalize Z[a](S, T.erase j₀) = z' at hZ ⊢
  generalize Z[a](S, (T.erase j₀).erase j₁) = q
  generalize ∑ k ∈ S, a k j₀ * Z[a](S.erase k, (T.erase j₀).erase j₁) = B
  generalize ∑ k ∈ S, a k j₀ * Z[a](S.erase k, T.erase j₀) = A
  rcases eq_or_ne (z' + A) 0 with h | h
  · simp [h]
  · field_simp
    ring

omit [DecidableEq ι] in
/-- **Talagrand, Lemma 7.3.6 (7.36).** `∑_{j ≠ j₀} R(j) = -u(j₀) + u(j₀)²`. No cardinality or
nonvanishing hypothesis is needed: when `card S ≥ card T` both sides vanish. -/
theorem sum_cavityR (hj₀ : j₀ ∈ T) :
    ∑ j ∈ T.erase j₀, R[a](S, T, j₀, j) =
      -(Z[a](S, T.erase j₀) / Z[a](S, T)) + (Z[a](S, T.erase j₀) / Z[a](S, T)) ^ 2 := by
  have h₁ := Finset.sum_embeddingSum_erase a (S := S) (T := T.erase j₀)
  have h₂ := Finset.sum_embeddingSum_erase a (S := S) (T := T)
  rw [← Finset.add_sum_erase _ _ hj₀] at h₂
  rw [card_erase_of_mem hj₀] at h₁
  simp only [← Finset.sum_div, sum_sub_distrib, ← mul_sum, ← Finset.sum_mul, h₁,
    eq_sub_of_add_eq' h₂]
  rcases lt_or_ge #S #T with h | h
  · rw [nsmul_eq_mul, nsmul_eq_mul, Nat.sub_right_comm,
      Nat.cast_sub (Nat.le_sub_of_add_le' (by omega))]
    generalize Z[a](S, T) = z
    generalize Z[a](S, T.erase j₀) = z'
    rcases eq_or_ne z 0 with hz | hz
    · simp [hz]
    · field_simp
      push_cast
      ring
  · rw [Finset.embeddingSum_eq_zero_of_card_lt a (S := S) (T := T.erase j₀)
      (by have := card_pos.2 ⟨j₀, hj₀⟩; rw [card_erase_of_mem hj₀]; omega)]
    simp

end Field

section Submatrix

variable [Semifield R]

omit [DecidableEq ι] in
/-- A column ratio of a subsystem, given by embeddings of its rows and columns, is a column ratio of
the large weight matrix. -/
theorem colRatio_comp_embedding {ι' κ' : Type*} [DecidableEq κ'] (a : ι → κ → R) (e : ι' ↪ ι)
    (f : κ' ↪ κ) (S : Finset ι') (T : Finset κ') (j : κ') :
    colRatio[fun x y => a (e x) (f y)](S, T, j) = colRatio[a](S.map e, T.map f, f j) := by
  rw [embeddingSum_comp, embeddingSum_comp, map_erase]

omit [DecidableEq κ] in
/-- A row ratio of a subsystem, given by embeddings of its rows and columns, is a row ratio of the
large weight matrix. -/
theorem rowRatio_comp_embedding {ι' κ' : Type*} [DecidableEq ι'] (a : ι → κ → R) (e : ι' ↪ ι)
    (f : κ' ↪ κ) (S : Finset ι') (T : Finset κ') (i : ι') :
    rowRatio[fun x y => a (e x) (f y)](S, T, i) = rowRatio[a](S.map e, T.map f, e i) := by
  rw [embeddingSum_comp, embeddingSum_comp, map_erase]

/-- The row ratio `w_{S,T}(i)` does not depend on a column outside `T`. -/
theorem rowRatio_update_column {T : Finset κ} {j : κ} (hj : j ∉ T) (a : ι → κ → R) (c : ι → R)
    (S : Finset ι) (i : ι) :
    rowRatio[fun k => Function.update (a k) j (c k)](S, T, i) = rowRatio[a](S, T, i) := by
  have hZ : ∀ A : Finset ι, Z[fun k => Function.update (a k) j (c k)](A, T) = Z[a](A, T) :=
    fun A => Finset.embeddingSum_congr (a := fun k => Function.update (a k) j (c k)) (b := a)
      fun _ _ _ h => Function.update_of_ne (ne_of_mem_of_not_mem h hj) _ _
  rw [hZ, hZ]

/-- The column ratio `u_{S,T}(j)` does not depend on a row outside `S`. -/
theorem colRatio_update_row {S : Finset ι} {i : ι} (hi : i ∉ S) (a : ι → κ → R) (r : κ → R)
    (T : Finset κ) (j : κ) :
    colRatio[Function.update a i r](S, T, j) = colRatio[a](S, T, j) := by
  have hZ : ∀ B : Finset κ, Z[Function.update a i r](S, B) = Z[a](S, B) :=
    fun B => Finset.embeddingSum_congr (a := Function.update a i r) (b := a)
      fun _ h j _ => congrFun (Function.update_of_ne (ne_of_mem_of_not_mem h hi) _ _) j
  rw [hZ, hZ]

end Submatrix

section Order

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {a : ι → κ → R} {S : Finset ι}
  {T : Finset κ} {i : ι} {j j₀ : κ}

omit [DecidableEq ι] in
/-- Nonnegative weights give `0 ≤ u(j)`. -/
theorem embeddingSum_erase_div_nonneg (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) :
    0 ≤ Z[a](S, T.erase j) / Z[a](S, T) :=
  div_nonneg (Finset.embeddingSum_nonneg fun x hx y hy => ha x hx y (mem_of_mem_erase hy))
    (Finset.embeddingSum_nonneg ha)

omit [DecidableEq ι] in
/-- Nonnegative weights give `u(j) ≤ 1` (Talagrand (7.8)), since `Z(S, T)` grows with `T`. -/
theorem embeddingSum_erase_div_le_one (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) :
    Z[a](S, T.erase j) / Z[a](S, T) ≤ 1 :=
  div_le_one_of_le₀ (Finset.embeddingSum_mono ha (erase_subset j T))
    (Finset.embeddingSum_nonneg ha)

omit [DecidableEq ι] in
/-- Positive weights and `card S < card T` give `0 < u(j)`. -/
theorem embeddingSum_erase_div_pos (ha : ∀ x ∈ S, ∀ y ∈ T, 0 < a x y) (hST : #S < #T)
    (hj : j ∈ T) : 0 < Z[a](S, T.erase j) / Z[a](S, T) :=
  div_pos (Finset.embeddingSum_pos (fun x hx y hy => ha x hx y (mem_of_mem_erase hy))
    (by rw [card_erase_of_mem hj]; omega)) (Finset.embeddingSum_pos ha hST.le)

omit [DecidableEq κ] in
/-- Positive weights and `card S ≤ card T` give `0 < w(i)` (Talagrand (7.8)). -/
theorem embeddingSum_erase_row_div_pos (ha : ∀ x ∈ S, ∀ y ∈ T, 0 < a x y) (hST : #S ≤ #T) :
    0 < Z[a](S.erase i, T) / Z[a](S, T) :=
  div_pos (Finset.embeddingSum_pos (fun x hx y hy => ha x (mem_of_mem_erase hx) y hy)
    ((card_erase_le).trans hST)) (Finset.embeddingSum_pos ha hST)

omit [DecidableEq ι] in
/-- **`|R(j)| ≤ 1`** for nonnegative weights. The book claims `|R| ≤ 2` (line after (7.31)); both
terms of `R` lie in `[0, 1]`, so their difference lies in `[-1, 1]`. -/
theorem abs_cavityR_le_one (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) :
    |R[a](S, T, j₀, j)| ≤ 1 := by
  have hz := Finset.embeddingSum_nonneg ha
  have hx := Finset.embeddingSum_mono ha ((erase_subset j (T.erase j₀)).trans (erase_subset _ _))
  have hy := Finset.embeddingSum_mono ha (erase_subset j T)
  have hy' := Finset.embeddingSum_mono ha (erase_subset j₀ T)
  have hx₀ := Finset.embeddingSum_nonneg (S := S) (T := (T.erase j₀).erase j) fun x hx y hy =>
    ha x hx y (mem_of_mem_erase (mem_of_mem_erase hy))
  have hy₀ := Finset.embeddingSum_nonneg (S := S) (T := T.erase j) fun x hx y hy =>
    ha x hx y (mem_of_mem_erase hy)
  have hy₀' := Finset.embeddingSum_nonneg (S := S) (T := T.erase j₀) fun x hx y hy =>
    ha x hx y (mem_of_mem_erase hy)
  generalize Z[a](S, T) = z at *
  generalize Z[a](S, (T.erase j₀).erase j) = x at *
  generalize Z[a](S, T.erase j) = y at *
  generalize Z[a](S, T.erase j₀) = y' at *
  rcases hz.eq_or_lt with rfl | hz
  · simp
  rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [mul_nonneg hz.le hx₀, mul_nonneg hy₀ hy₀',
    mul_le_mul hy hy' hy₀' hz.le,
    mul_le_mul_of_nonneg_left hx hz.le]

omit [DecidableEq ι] in
/-- The column ratios of a matrix with positive entries are in `[0, 1]`. -/
theorem colRatio_mem_Icc (ha : ∀ i j, 0 < a i j) (S : Finset ι) (T : Finset κ) (j : κ) :
    colRatio[a](S, T, j) ∈ Set.Icc (0 : R) 1 :=
  ⟨embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le,
    embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le⟩

omit [DecidableEq ι] in
/-- For a matrix with positive entries and `#S ≤ #T`, the column ratios sum to `#T - #S` (7.26). -/
theorem sum_colRatio (ha : ∀ i j, 0 < a i j) (hST : #S ≤ #T) :
    ∑ j ∈ T, colRatio[a](S, T, j) = ((#T - #S : ℕ) : R) :=
  sum_embeddingSum_erase_div a (Finset.embeddingSum_pos (fun x _ y _ => ha x y) hST).ne'

omit [DecidableEq κ] in
/-- The row ratios of a matrix with positive entries are nonnegative. -/
theorem rowRatio_nonneg (ha : ∀ i j, 0 < a i j) (S : Finset ι) (T : Finset κ) (i : ι) :
    0 ≤ rowRatio[a](S, T, i) :=
  div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
    (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)

/-- **The column ratio of a replaced column.** If the column `j` of a matrix with positive entries
is replaced by `c`, its column ratio is `(1 + ∑ k ∈ S, c k * w(k))⁻¹`, where the row ratios `w`
belong to the system without the column `j`. -/
theorem colRatio_update_column_self (hj : j ∈ T) (hST : #S ≤ #(T.erase j))
    (ha : ∀ x y, 0 < a x y) (c : ι → R) :
    colRatio[fun i => Function.update (a i) j (c i)](S, T, j) =
      (1 + ∑ k ∈ S, c k * rowRatio[a](S, T.erase j, k))⁻¹ := by
  have hZ : Z[fun i => Function.update (a i) j (c i)](S, T.erase j) ≠ 0 := by
    rw [Finset.embeddingSum_congr (a := fun i => Function.update (a i) j (c i)) (b := a)
      fun _ _ _ h => Function.update_of_ne (ne_of_mem_erase h) _ _]
    exact (Finset.embeddingSum_pos (fun x _ y _ => ha x y) hST).ne'
  refine (embeddingSum_erase_div_eq_inv
    (fun i => Function.update (a i) j (c i)) hj hZ).trans ?_
  simp only [Function.update_self, rowRatio_update_column (notMem_erase j T)]

end Order

end SpinGlasses
