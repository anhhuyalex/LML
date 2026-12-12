/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.EmbeddingSumCorrelation
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatios

/-!
# Monotonicity of the cavity ratios (assignment problem, Section 7.4)

For nonnegative weights, the negative correlation of embedding sums
(`Finset.embeddingSum_mul_erase_erase_le`, `Finset.embeddingSum_erase_row_mul_erase_le`) says
that the column ratio `u(j) = Z(S, T - j) / Z(S, T)` *decreases* when another column `j₀` is
removed and *increases* when a row `i` is removed. Together with the conservation law (7.26),
`∑_j u(j) = card T - card S`, this controls the cavity differences pointwise:

* `cavityR_nonpos`: `R(j) ≤ 0` for `j ≠ j₀`;
* `sum_abs_cavityR`, `sum_sq_cavityR_le`: `∑_{j ≠ j₀} |R(j)| = u(j₀) (1 - u(j₀)) ≤ 1/4` and
  `∑_{j ≠ j₀} R(j)² ≤ 1/16` (the book only uses `|R| ≤ 2`);
* `sum_sub_embeddingSum_erase_erase_div`, `sum_sq_sub_embeddingSum_erase_erase_div_le`: the
  differences `u(j) - u'(j) ≥ 0` between the systems `(S, T)` and `(S, T - j₀)` sum to
  `1 - u(j₀)`, so their squares sum to at most `1` (the pointwise content of (7.46));
* `sum_sub_embeddingSum_erase_row_div`, `sum_sq_sub_embeddingSum_erase_row_div_le`: the
  differences `u_{S - i}(j) - u_S(j) ≥ 0` sum to `1`, so their squares sum to at most `1` (the
  pointwise content of (7.47)).

These replace the recursion in Talagrand's proof of Theorem 7.4.1 by direct bounds.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.4.
-/

@[expose] public section

open Finset
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : ι → κ → R} {S : Finset ι} {T : Finset κ}

omit [DecidableEq ι] in
/-- Removing the column `j₀` decreases the column ratio of another column `j`:
`Z(S, T - j₀ - j) / Z(S, T - j₀) ≤ Z(S, T - j) / Z(S, T)`. -/
theorem embeddingSum_erase_erase_div_le (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {j j₀ : κ}
    (hj : j ≠ j₀) :
    Z[a](S, (T.erase j₀).erase j) / Z[a](S, T.erase j₀) ≤ Z[a](S, T.erase j) / Z[a](S, T) := by
  have hC := Finset.embeddingSum_mul_erase_erase_le ha hj.symm
  have hz' := Finset.embeddingSum_nonneg (S := S) (T := T.erase j₀) fun x hx y hy =>
    ha x hx y (mem_of_mem_erase hy)
  have hzz' := Finset.embeddingSum_mono ha (erase_subset j₀ T)
  have hy := embeddingSum_erase_div_nonneg (j := j) ha
  rcases hz'.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hy
  · rw [div_le_div_iff₀ h (h.trans_le hzz')]
    linarith [mul_comm (Z[a](S, T.erase j₀)) (Z[a](S, T.erase j))]

omit [DecidableEq κ] in
/-- If the system without the row `i` has `Z(S - i, T) = 0`, so has the full system. -/
theorem embeddingSum_eq_zero_of_erase_row (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {i : ι}
    (h : Z[a](S.erase i, T) = 0) : Z[a](S, T) = 0 := by
  classical
  by_cases hi : i ∈ S
  · rw [Finset.embeddingSum_eq_sum_mul_erase a hi]
    refine sum_eq_zero fun l hl => ?_
    have h0 := Finset.embeddingSum_nonneg (S := S.erase i) (T := T.erase l) (a := a)
      fun x hx y hy => ha x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    have h1 := Finset.embeddingSum_mono (S := S.erase i) (a := a)
      (fun x hx y hy => ha x (mem_of_mem_erase hx) y hy) (erase_subset l T)
    rw [le_antisymm (h1.trans h.le) h0, mul_zero]
  · rwa [erase_eq_of_notMem hi] at h

/-- Removing the row `i` increases every column ratio:
`Z(S, T - j) / Z(S, T) ≤ Z(S - i, T - j) / Z(S - i, T)`. -/
theorem embeddingSum_erase_div_le_erase_row_div (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) (i : ι)
    (j : κ) :
    Z[a](S, T.erase j) / Z[a](S, T) ≤ Z[a](S.erase i, T.erase j) / Z[a](S.erase i, T) := by
  have hX := Finset.embeddingSum_erase_row_mul_erase_le ha i j
  have haS : ∀ x ∈ S.erase i, ∀ y ∈ T, 0 ≤ a x y := fun x hx y hy => ha x (mem_of_mem_erase hx) y hy
  have hz := Finset.embeddingSum_nonneg ha
  have hp := Finset.embeddingSum_nonneg haS
  have hq := embeddingSum_erase_div_nonneg (j := j) haS
  rcases hz.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hq
  rcases hp.eq_or_lt with h' | h'
  · exact absurd (embeddingSum_eq_zero_of_erase_row ha h'.symm) h.ne'
  rw [div_le_div_iff₀ h h']
  linarith [mul_comm (Z[a](S.erase i, T)) (Z[a](S, T.erase j))]

omit [DecidableEq ι] in
/-- **`R(j) ≤ 0`** for nonnegative weights and `j ≠ j₀` (negative correlation of the columns
`j` and `j₀`). -/
theorem cavityR_nonpos (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {j j₀ : κ} (hj : j ≠ j₀) :
    R[a](S, T, j₀, j) ≤ 0 := by
  have hC := Finset.embeddingSum_mul_erase_erase_le ha hj.symm
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  linarith [mul_comm (Z[a](S, T.erase j₀)) (Z[a](S, T.erase j))]

omit [DecidableEq ι] in
/-- **`∑_{j ≠ j₀} |R(j)| = u(j₀) (1 - u(j₀))`** for nonnegative weights (from (7.36) and
`R ≤ 0`). -/
theorem sum_abs_cavityR (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {j₀ : κ} (hj₀ : j₀ ∈ T) :
    ∑ j ∈ T.erase j₀, |R[a](S, T, j₀, j)| =
      Z[a](S, T.erase j₀) / Z[a](S, T) - (Z[a](S, T.erase j₀) / Z[a](S, T)) ^ 2 := by
  rw [sum_congr rfl fun j hj => abs_of_nonpos (cavityR_nonpos ha (ne_of_mem_erase hj)),
    sum_neg_distrib, sum_cavityR a hj₀]
  ring

omit [DecidableEq ι] in
/-- **`∑_{j ≠ j₀} R(j)² ≤ 1/16`** for nonnegative weights. -/
theorem sum_sq_cavityR_le (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {j₀ : κ} (hj₀ : j₀ ∈ T) :
    ∑ j ∈ T.erase j₀, R[a](S, T, j₀, j) ^ 2 ≤ 1 / 16 := by
  have h := sum_abs_cavityR ha hj₀
  have h0 := embeddingSum_erase_div_nonneg (j := j₀) ha
  have h1 := embeddingSum_erase_div_le_one (j := j₀) ha
  calc ∑ j ∈ T.erase j₀, R[a](S, T, j₀, j) ^ 2 = ∑ j ∈ T.erase j₀, |R[a](S, T, j₀, j)| ^ 2 :=
        sum_congr rfl fun j _ => (sq_abs _).symm
    _ ≤ (∑ j ∈ T.erase j₀, |R[a](S, T, j₀, j)|) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
    _ ≤ 1 / 16 := by
        rw [h]
        generalize Z[a](S, T.erase j₀) / Z[a](S, T) = u at h0 h1
        nlinarith [sq_nonneg (u - 1 / 2), mul_nonneg h0 (sub_nonneg.2 h1)]

omit [DecidableEq ι] in
/-- **The column differences sum to `1 - u(j₀)`.** If `Z(S, T - j₀) ≠ 0`,
`∑_{j ≠ j₀} (Z(S, T - j) / Z(S, T) - Z(S, T - j₀ - j) / Z(S, T - j₀)) = 1 - u(j₀)`. -/
theorem sum_sub_embeddingSum_erase_erase_div (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {j₀ : κ}
    (hj₀ : j₀ ∈ T) (hZ' : Z[a](S, T.erase j₀) ≠ 0) :
    ∑ j ∈ T.erase j₀, (Z[a](S, T.erase j) / Z[a](S, T) -
        Z[a](S, (T.erase j₀).erase j) / Z[a](S, T.erase j₀)) =
      1 - Z[a](S, T.erase j₀) / Z[a](S, T) := by
  have hz' := Finset.embeddingSum_nonneg (S := S) (T := T.erase j₀) fun x hx y hy =>
    ha x hx y (mem_of_mem_erase hy)
  have hZ : Z[a](S, T) ≠ 0 :=
    ((lt_of_le_of_ne hz' hZ'.symm).trans_le (Finset.embeddingSum_mono ha (erase_subset j₀ T))).ne'
  have hcard : #S < #T := by
    by_contra h
    exact hZ' (Finset.embeddingSum_eq_zero_of_card_lt a (by
      rw [card_erase_of_mem hj₀]; have := card_pos.2 ⟨j₀, hj₀⟩; omega))
  have h₁ := sum_embeddingSum_erase_div a hZ
  have h₂ := sum_embeddingSum_erase_div a hZ'
  rw [← add_sum_erase _ _ hj₀] at h₁
  rw [sum_sub_distrib, h₂, eq_sub_of_add_eq' h₁, card_erase_of_mem hj₀,
    show #T - #S = (#T - 1 - #S) + 1 by omega]
  push_cast
  ring

/-- **The row differences sum to `1`.** If `i ∈ S` and `Z(S, T) ≠ 0`,
`∑_{j ∈ T} (Z(S - i, T - j) / Z(S - i, T) - Z(S, T - j) / Z(S, T)) = 1`. -/
theorem sum_sub_embeddingSum_erase_row_div (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {i : ι}
    (hi : i ∈ S) (hZ : Z[a](S, T) ≠ 0) :
    ∑ j ∈ T, (Z[a](S.erase i, T.erase j) / Z[a](S.erase i, T) -
        Z[a](S, T.erase j) / Z[a](S, T)) = 1 := by
  have hP : Z[a](S.erase i, T) ≠ 0 := fun h => hZ (embeddingSum_eq_zero_of_erase_row ha h)
  have hcard : #S ≤ #T := by
    by_contra h
    exact hZ (Finset.embeddingSum_eq_zero_of_card_lt a (by omega))
  have hS := card_pos.2 ⟨i, hi⟩
  rw [sum_sub_distrib, sum_embeddingSum_erase_div a hP, sum_embeddingSum_erase_div a hZ,
    card_erase_of_mem hi, show #T - (#S - 1) = (#T - #S) + 1 by omega]
  push_cast
  ring

omit [DecidableEq ι] in
/-- **Pointwise content of (7.46).** If `Z(S, T - j₀) ≠ 0`, the squared column differences
between the systems `(S, T)` and `(S, T - j₀)` sum to at most `1`. -/
theorem sum_sq_sub_embeddingSum_erase_erase_div_le (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {j₀ : κ}
    (hj₀ : j₀ ∈ T) (hZ' : Z[a](S, T.erase j₀) ≠ 0) :
    ∑ j ∈ T.erase j₀, (Z[a](S, T.erase j) / Z[a](S, T) -
        Z[a](S, (T.erase j₀).erase j) / Z[a](S, T.erase j₀)) ^ 2 ≤ 1 := by
  have h0 : ∀ j ∈ T.erase j₀, 0 ≤ Z[a](S, T.erase j) / Z[a](S, T) -
      Z[a](S, (T.erase j₀).erase j) / Z[a](S, T.erase j₀) := fun j hj =>
    sub_nonneg.2 (embeddingSum_erase_erase_div_le ha (ne_of_mem_erase hj))
  have hs := sum_sub_embeddingSum_erase_erase_div ha hj₀ hZ'
  have hu := embeddingSum_erase_div_nonneg (j := j₀) ha
  have hu1 := embeddingSum_erase_div_le_one (j := j₀) ha
  refine (sum_sq_le_sq_sum_of_nonneg h0).trans ?_
  rw [hs]
  nlinarith

/-- **Pointwise content of (7.47).** If `i ∈ S` and `Z(S, T) ≠ 0`, the squared column
differences between the systems `(S - i, T)` and `(S, T)` sum to at most `1`. -/
theorem sum_sq_sub_embeddingSum_erase_row_div_le (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) {i : ι}
    (hi : i ∈ S) (hZ : Z[a](S, T) ≠ 0) :
    ∑ j ∈ T, (Z[a](S.erase i, T.erase j) / Z[a](S.erase i, T) -
        Z[a](S, T.erase j) / Z[a](S, T)) ^ 2 ≤ 1 := by
  refine (sum_sq_le_sq_sum_of_nonneg fun j _ =>
    sub_nonneg.2 (embeddingSum_erase_div_le_erase_row_div ha i j)).trans ?_
  rw [sum_sub_embeddingSum_erase_row_div ha hi hZ]
  norm_num

end SpinGlasses
