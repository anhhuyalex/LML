/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.EmbeddingSum

/-!
# Negative correlation of embedding sums

For nonnegative weights `a` in an ordered commutative semiring, the embedding sums
`Z(S, T) = Z[a](S, T)` (rectangular permanents, `open scoped EmbeddingSum`) satisfy three
log-submodularity inequalities:

* `Finset.embeddingSum_mul_erase_erase_le`: for distinct columns `k ≠ k'`,
  `Z(S, T) Z(S, T - k - k') ≤ Z(S, T - k) Z(S, T - k')`;
* `Finset.embeddingSum_mul_erase_erase_row_le`: for distinct rows `i ≠ i'`,
  `Z(S, T) Z(S - i - i', T) ≤ Z(S - i, T) Z(S - i', T)`;
* `Finset.embeddingSum_erase_row_mul_erase_le`: for a row `i` and a column `j`,
  `Z(S - i, T) Z(S, T - j) ≤ Z(S, T) Z(S - i, T - j)`.

In probabilistic terms, under the Gibbs measure on injections `S ↪ T` the events "the column `k`
is not used" and "the column `k'` is not used" are negatively correlated. For the assignment
problem of Talagrand's Chapter 7 this says that the cavity ratio `u(j) = Z(S, T - j) / Z(S, T)`
decreases when another column is removed and increases when a row is removed; it gives
`R(j) ≤ 0` and, with the conservation law (7.26), the decoupling bounds of Section 7.4 without
the recursion of Theorem 7.4.1.

## Implementation notes

The three inequalities are proved together by strong induction on the row set: the row inequality
for `S` follows from the column inequality for `S - i - i'` (expand along the rows `i` and `i'`
and compare term by term), and the column and mixed inequalities for `S` follow from the row
inequality for `S` (expand along the columns). No hypothesis is placed on the cardinalities, and
the rows and columns need not belong to `S` and `T`: otherwise both sides agree.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.4.
-/

@[expose] public section

open Finset
open scoped EmbeddingSum

namespace Finset

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommSemiring R] [PartialOrder R]
  [IsOrderedRing R] {a : ι → κ → R} {S : Finset ι} {T : Finset κ}

/-- **Rows from columns.** If the column inequality holds for the rows `S - i - i'`, then the
row inequality holds for the rows `i ≠ i'` of `S`. -/
theorem embeddingSum_mul_erase_erase_row_le_of_column {i i' : ι} (hi : i ∈ S) (hi' : i' ∈ S)
    (hii' : i ≠ i') (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y)
    (hC : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' →
      Z[a]((S.erase i).erase i', T) * Z[a]((S.erase i).erase i', (T.erase k).erase k') ≤
        Z[a]((S.erase i).erase i', T.erase k) * Z[a]((S.erase i).erase i', T.erase k')) :
    Z[a](S, T) * Z[a]((S.erase i).erase i', T) ≤ Z[a](S.erase i, T) * Z[a](S.erase i', T) := by
  have hi'' : i' ∈ S.erase i := mem_erase.2 ⟨hii'.symm, hi'⟩
  set S' := (S.erase i).erase i'
  have hS' : Z[a](S.erase i', T) = ∑ k ∈ T, a i k * Z[a](S', T.erase k) := by
    rw [embeddingSum_eq_sum_mul_erase a (mem_erase.2 ⟨hii', hi⟩), erase_right_comm]
  have hnn : ∀ k ∈ T, ∀ k' ∈ T, 0 ≤ a i k * a i' k' := fun k hk k' hk' =>
    mul_nonneg (ha i hi k hk) (ha i' hi' k' hk')
  have hZnn : ∀ U ⊆ T, 0 ≤ Z[a](S', U) := fun U hU => embeddingSum_nonneg fun x hx y hy =>
    ha x (mem_of_mem_erase (mem_of_mem_erase hx)) y (hU hy)
  rw [mul_comm (Z[a](S.erase i, T)), embeddingSum_eq_sum_mul_erase a hi,
    embeddingSum_eq_sum_mul_erase a hi'', hS', sum_mul T,
    sum_mul_sum T T]
  refine sum_le_sum fun k hk => ?_
  rw [embeddingSum_eq_sum_mul_erase a hi'', mul_sum (T.erase k), sum_mul (T.erase k)]
  calc ∑ k' ∈ T.erase k, a i k * (a i' k' * Z[a](S', (T.erase k).erase k')) * Z[a](S', T)
      ≤ ∑ k' ∈ T.erase k, a i k * Z[a](S', T.erase k) * (a i' k' * Z[a](S', T.erase k')) :=
        sum_le_sum fun k' hk' => by
          have := hC k hk k' (mem_of_mem_erase hk') (ne_of_mem_erase hk').symm
          calc a i k * (a i' k' * Z[a](S', (T.erase k).erase k')) * Z[a](S', T)
              = a i k * a i' k' * (Z[a](S', T) * Z[a](S', (T.erase k).erase k')) := by ring
            _ ≤ a i k * a i' k' * (Z[a](S', T.erase k) * Z[a](S', T.erase k')) :=
                mul_le_mul_of_nonneg_left this (hnn k hk k' (mem_of_mem_erase hk'))
            _ = _ := by ring
    _ ≤ ∑ k' ∈ T, a i k * Z[a](S', T.erase k) * (a i' k' * Z[a](S', T.erase k')) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset k T) fun k' hk' _ => by
          calc (0 : R) ≤ a i k * a i' k' * (Z[a](S', T.erase k) * Z[a](S', T.erase k')) :=
                mul_nonneg (hnn k hk k' hk') (mul_nonneg (hZnn _ (erase_subset k T))
                  (hZnn _ (erase_subset k' T)))
            _ = _ := by ring

/-- **Columns from rows.** If the row inequality holds for the rows of `S` and the columns
`T - k - k'`, then the column inequality holds for the columns `k ≠ k'` of `T`. -/
theorem embeddingSum_mul_erase_erase_le_of_row {k k' : κ} (hk : k ∈ T) (hk' : k' ∈ T)
    (hkk' : k ≠ k') (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y)
    (hR : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' →
      Z[a](S, (T.erase k).erase k') * Z[a]((S.erase i).erase i', (T.erase k).erase k') ≤
        Z[a](S.erase i, (T.erase k).erase k') * Z[a](S.erase i', (T.erase k).erase k')) :
    Z[a](S, T) * Z[a](S, (T.erase k).erase k') ≤ Z[a](S, T.erase k) * Z[a](S, T.erase k') := by
  have hk'' : k' ∈ T.erase k := mem_erase.2 ⟨hkk'.symm, hk'⟩
  set C := (T.erase k).erase k'
  have hnn : ∀ i ∈ S, ∀ i' ∈ S, 0 ≤ a i k * a i' k' := fun i hi i' hi' =>
    mul_nonneg (ha i hi k hk) (ha i' hi' k' hk')
  have hZnn : ∀ U ⊆ S, 0 ≤ Z[a](U, C) := fun U hU => embeddingSum_nonneg fun x hx y hy =>
    ha x (hU hx) y (mem_of_mem_erase (mem_of_mem_erase hy))
  -- `Z(S, T - k) = z₀ + B`, `Z(S, T - k') = z₀ + A`, `Z(S, T) = z₀ + B + A + D`.
  have hTk : Z[a](S, T.erase k) = Z[a](S, C) + ∑ i' ∈ S, a i' k' * Z[a](S.erase i', C) :=
    embeddingSum_eq_erase_add_sum_mul a hk''
  have hTk' : Z[a](S, T.erase k') = Z[a](S, C) + ∑ i ∈ S, a i k * Z[a](S.erase i, C) := by
    rw [embeddingSum_eq_erase_add_sum_mul a (mem_erase.2 ⟨hkk', hk⟩), erase_right_comm]
  have hT : Z[a](S, T) = Z[a](S, T.erase k) + (∑ i ∈ S, a i k * Z[a](S.erase i, C) +
      ∑ i ∈ S, a i k * ∑ i' ∈ S.erase i, a i' k' * Z[a]((S.erase i).erase i', C)) := by
    rw [embeddingSum_eq_erase_add_sum_mul a hk, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [embeddingSum_eq_erase_add_sum_mul a hk'', mul_add]
  have hD : Z[a](S, C) * ∑ i ∈ S, a i k * ∑ i' ∈ S.erase i, a i' k' *
      Z[a]((S.erase i).erase i', C) ≤
      (∑ i ∈ S, a i k * Z[a](S.erase i, C)) * ∑ i' ∈ S, a i' k' * Z[a](S.erase i', C) := by
    rw [mul_comm, sum_mul S, sum_mul_sum S S]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum (S.erase i), sum_mul (S.erase i)]
    calc ∑ i' ∈ S.erase i, a i k * (a i' k' * Z[a]((S.erase i).erase i', C)) * Z[a](S, C)
        ≤ ∑ i' ∈ S.erase i, a i k * Z[a](S.erase i, C) * (a i' k' * Z[a](S.erase i', C)) :=
          sum_le_sum fun i' hi' => by
            have := hR i hi i' (mem_of_mem_erase hi') (ne_of_mem_erase hi').symm
            calc a i k * (a i' k' * Z[a]((S.erase i).erase i', C)) * Z[a](S, C)
                = a i k * a i' k' * (Z[a](S, C) * Z[a]((S.erase i).erase i', C)) := by ring
              _ ≤ a i k * a i' k' * (Z[a](S.erase i, C) * Z[a](S.erase i', C)) :=
                  mul_le_mul_of_nonneg_left this (hnn i hi i' (mem_of_mem_erase hi'))
              _ = _ := by ring
      _ ≤ ∑ i' ∈ S, a i k * Z[a](S.erase i, C) * (a i' k' * Z[a](S.erase i', C)) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun i' hi' _ => by
            calc (0 : R) ≤ a i k * a i' k' * (Z[a](S.erase i, C) * Z[a](S.erase i', C)) :=
                  mul_nonneg (hnn i hi i' hi') (mul_nonneg (hZnn _ (erase_subset i S))
                    (hZnn _ (erase_subset i' S)))
              _ = _ := by ring
  rw [hT, hTk, hTk']
  calc (Z[a](S, C) + ∑ i' ∈ S, a i' k' * Z[a](S.erase i', C) +
        (∑ i ∈ S, a i k * Z[a](S.erase i, C) + ∑ i ∈ S, a i k * ∑ i' ∈ S.erase i, a i' k' *
          Z[a]((S.erase i).erase i', C))) * Z[a](S, C)
      = (Z[a](S, C) + ∑ i' ∈ S, a i' k' * Z[a](S.erase i', C)) * Z[a](S, C) +
          Z[a](S, C) * ∑ i ∈ S, a i k * Z[a](S.erase i, C) +
          Z[a](S, C) * ∑ i ∈ S, a i k * ∑ i' ∈ S.erase i, a i' k' *
            Z[a]((S.erase i).erase i', C) := by ring
    _ ≤ (Z[a](S, C) + ∑ i' ∈ S, a i' k' * Z[a](S.erase i', C)) * Z[a](S, C) +
          Z[a](S, C) * ∑ i ∈ S, a i k * Z[a](S.erase i, C) +
          (∑ i ∈ S, a i k * Z[a](S.erase i, C)) * ∑ i' ∈ S, a i' k' * Z[a](S.erase i', C) :=
        add_le_add_right hD _
    _ = _ := by ring

omit [DecidableEq ι] in
/-- **Negative correlation of two columns.** For nonnegative weights and distinct columns
`k ≠ k'`, `Z(S, T) Z(S, T - k - k') ≤ Z(S, T - k) Z(S, T - k')`. -/
theorem embeddingSum_mul_erase_erase_le (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {k k' : κ}
    (hkk' : k ≠ k') :
    Z[a](S, T) * Z[a](S, (T.erase k).erase k') ≤ Z[a](S, T.erase k) * Z[a](S, T.erase k') := by
  classical
  induction S using Finset.strongInduction generalizing T k k' with
  | H S ih =>
    by_cases hk : k ∈ T
    · by_cases hk' : k' ∈ T
      · refine embeddingSum_mul_erase_erase_le_of_row hk hk' hkk' ha fun i hi i' hi' hii' => ?_
        have hi'' : i' ∈ S.erase i := mem_erase.2 ⟨hii'.symm, hi'⟩
        refine embeddingSum_mul_erase_erase_row_le_of_column hi hi' hii'
          (fun x hx y hy => ha x hx y (mem_of_mem_erase (mem_of_mem_erase hy)))
          fun l _ l' _ hll' => ih _ ?_ (fun x hx y hy => ha x
            (mem_of_mem_erase (mem_of_mem_erase hx)) y (mem_of_mem_erase (mem_of_mem_erase hy)))
            hll'
        exact ((erase_ssubset hi'').trans_subset (erase_subset i S))
      · rw [erase_eq_of_notMem hk', erase_eq_of_notMem (fun h => hk' (mem_of_mem_erase h)),
          mul_comm]
    · rw [erase_eq_of_notMem hk]

omit [DecidableEq κ] in
/-- **Negative correlation of two rows.** For nonnegative weights and distinct rows `i ≠ i'`,
`Z(S, T) Z(S - i - i', T) ≤ Z(S - i, T) Z(S - i', T)`. -/
theorem embeddingSum_mul_erase_erase_row_le (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {i i' : ι}
    (hii' : i ≠ i') :
    Z[a](S, T) * Z[a]((S.erase i).erase i', T) ≤ Z[a](S.erase i, T) * Z[a](S.erase i', T) := by
  classical
  by_cases hi : i ∈ S
  · by_cases hi' : i' ∈ S
    · exact embeddingSum_mul_erase_erase_row_le_of_column hi hi' hii' ha fun k _ k' _ hkk' =>
        embeddingSum_mul_erase_erase_le (fun x hx y hy => ha x
          (mem_of_mem_erase (mem_of_mem_erase hx)) y hy) hkk'
    · rw [erase_eq_of_notMem hi', erase_eq_of_notMem (fun h => hi' (mem_of_mem_erase h)),
        mul_comm]
  · rw [erase_eq_of_notMem hi]

/-- **A row against a column.** For nonnegative weights, a row `i` and a column `j`,
`Z(S - i, T) Z(S, T - j) ≤ Z(S, T) Z(S - i, T - j)`: removing a row makes every column more
likely to be unused. -/
theorem embeddingSum_erase_row_mul_erase_le (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) (i : ι)
    (j : κ) :
    Z[a](S.erase i, T) * Z[a](S, T.erase j) ≤ Z[a](S, T) * Z[a](S.erase i, T.erase j) := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ T
    · set C := T.erase j
      have haC : ∀ x ∈ S, ∀ y ∈ C, 0 ≤ a x y := fun x hx y hy => ha x hx y (mem_of_mem_erase hy)
      have hZnn : ∀ U ⊆ S, 0 ≤ Z[a](U, C) := fun U hU =>
        embeddingSum_nonneg fun x hx y hy => haC x (hU hx) y hy
      have hR : ∑ k ∈ S.erase i, a k j * Z[a]((S.erase i).erase k, C) * Z[a](S, C) ≤
          ∑ k ∈ S, a k j * Z[a](S.erase k, C) * Z[a](S.erase i, C) := by
        refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
          (erase_subset i S) fun k hk _ => ?_)
        · have := embeddingSum_mul_erase_erase_row_le haC (ne_of_mem_erase hk).symm
          calc a k j * Z[a]((S.erase i).erase k, C) * Z[a](S, C)
              = a k j * (Z[a](S, C) * Z[a]((S.erase i).erase k, C)) := by ring
            _ ≤ a k j * (Z[a](S.erase i, C) * Z[a](S.erase k, C)) :=
                mul_le_mul_of_nonneg_left this (ha k (mem_of_mem_erase hk) j hj)
            _ = _ := by ring
        · exact mul_nonneg (mul_nonneg (ha k hk j hj) (hZnn _ (erase_subset k S)))
            (hZnn _ (erase_subset i S))
      rw [embeddingSum_eq_erase_add_sum_mul a hj, embeddingSum_eq_erase_add_sum_mul a hj,
        add_mul, add_mul, sum_mul S, sum_mul (S.erase i),
        mul_comm (Z[a](S.erase i, C)) (Z[a](S, C))]
      exact add_le_add_right hR _
    · rw [erase_eq_of_notMem hj, mul_comm]
  · rw [erase_eq_of_notMem hi]

end Finset
