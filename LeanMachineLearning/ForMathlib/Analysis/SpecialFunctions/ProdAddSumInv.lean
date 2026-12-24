/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.MeanInequalities

/-!
# Lower bounds for `s ∏ x i + ∑ (x i)⁻¹`

The mean inequality applied to the `n + 1` numbers `s ∏ x i` and `(x i)⁻¹`, whose product is `s`.

## Main results

* `Real.card_add_one_mul_rpow_le_mul_prod_add_sum_inv`: the lower bound `(n + 1) s^(1/(n+1))` over
  all positive `x`.
* `Real.mul_prod_add_sum_inv_eq_iff`: it is attained only at `x i = s^(-1/(n+1))`.
* `Real.add_card_le_mul_prod_add_sum_inv`: for `s ≤ 1` and `x` in `(0, 1]` the minimum is at
  `x = 1`.
-/

public section

open Finset

namespace Real

variable {ι : Type*} {t : Finset ι} {x : ι → ℝ} {s : ℝ}

/-- The product of the numbers `s ∏ x i` and `(x i)⁻¹` is `s`. -/
private lemma prod_insertNone_rpow (hs : 0 ≤ s) (hx : ∀ i ∈ t, 0 < x i) (w : ℝ) :
    ∏ j ∈ insertNone t, (j.elim (s * ∏ i ∈ t, x i) fun i => (x i)⁻¹) ^ w = s ^ w := by
  have hP : 0 < ∏ i ∈ t, x i := prod_pos hx
  rw [prod_insertNone]
  simp only [Option.elim_none, Option.elim_some]
  rw [finsetProd_rpow _ _ (fun i hi => inv_nonneg.2 (hx i hi).le), prod_inv_distrib,
    ← mul_rpow (mul_nonneg hs hP.le) (inv_nonneg.2 hP.le), mul_assoc, mul_inv_cancel₀ hP.ne',
    mul_one]

private lemma sum_insertNone_const_mul (w : ℝ) :
    ∑ j ∈ insertNone t, w * (j.elim (s * ∏ i ∈ t, x i) fun i => (x i)⁻¹)
      = w * (s * ∏ i ∈ t, x i + ∑ i ∈ t, (x i)⁻¹) := by
  simp [sum_insertNone, mul_add, mul_sum]

/-- **The mean inequality for `s ∏ x i + ∑ (x i)⁻¹`**. -/
theorem card_add_one_mul_rpow_le_mul_prod_add_sum_inv (hs : 0 ≤ s) (hx : ∀ i ∈ t, 0 < x i) :
    (#t + 1) * s ^ ((#t + 1 : ℝ)⁻¹) ≤ s * ∏ i ∈ t, x i + ∑ i ∈ t, (x i)⁻¹ := by
  have hn : (0 : ℝ) < #t + 1 := by positivity
  have h := geom_mean_le_arith_mean_weighted (insertNone t) (fun _ => (#t + 1 : ℝ)⁻¹)
    (fun j => j.elim (s * ∏ i ∈ t, x i) fun i => (x i)⁻¹) (fun _ _ => (inv_pos.2 hn).le)
    (by simp [card_insertNone, mul_inv_cancel₀ hn.ne']) fun j hj => by
      cases j with
      | none => exact mul_nonneg hs (prod_pos hx).le
      | some i => exact inv_nonneg.2 (hx i (some_mem_insertNone.1 hj)).le
  rw [prod_insertNone_rpow hs hx, sum_insertNone_const_mul, inv_mul_eq_div,
    le_div_iff₀' hn] at h
  exact h

/-- **The equality case**: the bound is attained exactly at `x i = s^(-1/(n+1))`. -/
theorem mul_prod_add_sum_inv_eq_iff (hs : 0 < s) (hx : ∀ i ∈ t, 0 < x i) :
    s * ∏ i ∈ t, x i + ∑ i ∈ t, (x i)⁻¹ = (#t + 1) * s ^ ((#t + 1 : ℝ)⁻¹)
      ↔ ∀ i ∈ t, x i = (s ^ ((#t + 1 : ℝ)⁻¹))⁻¹ := by
  have hn : (0 : ℝ) < #t + 1 := by positivity
  set r := s ^ ((#t + 1 : ℝ)⁻¹) with hr
  have hr0 : 0 < r := rpow_pos_of_pos hs _
  refine ⟨fun heq i hi => ?_, fun h => ?_⟩
  · have h := (geom_mean_eq_arith_mean_weighted_iff_of_pos' (insertNone t)
      (fun _ => (#t + 1 : ℝ)⁻¹) (fun j => j.elim (s * ∏ i ∈ t, x i) fun i => (x i)⁻¹)
      (fun _ _ => inv_pos.2 hn) (by simp [card_insertNone, mul_inv_cancel₀ hn.ne'])
      fun j hj => by
        cases j with
        | none => exact mul_nonneg hs.le (prod_pos hx).le
        | some i => exact inv_nonneg.2 (hx i (some_mem_insertNone.1 hj)).le).1
      (by rw [prod_insertNone_rpow hs.le hx, sum_insertNone_const_mul, heq,
        inv_mul_cancel_left₀ hn.ne'])
      (some i) (some_mem_insertNone.2 hi)
    rw [sum_insertNone_const_mul, heq, inv_mul_cancel_left₀ hn.ne'] at h
    rw [← h]
    exact (inv_inv _).symm
  · have hrn : r ^ (#t + 1) = s := by
      rw [hr, ← rpow_natCast, ← rpow_mul hs.le]
      push_cast
      rw [inv_mul_cancel₀ hn.ne', rpow_one]
    rw [prod_congr rfl h, sum_congr rfl fun i hi => by rw [h i hi, inv_inv], prod_const,
      sum_const, nsmul_eq_mul, ← hrn, pow_succ', inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hr0.ne'), mul_one]
    ring

/-- The Weierstrass product inequality. -/
private lemma one_sub_sum_one_sub_le_prod (h0 : ∀ i ∈ t, 0 ≤ x i) (h1 : ∀ i ∈ t, x i ≤ 1) :
    1 - ∑ i ∈ t, (1 - x i) ≤ ∏ i ∈ t, x i := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a u ha ih =>
    have h0' : ∀ i ∈ u, 0 ≤ x i := fun i hi => h0 i (mem_cons_of_mem hi)
    have h1' : ∀ i ∈ u, x i ≤ 1 := fun i hi => h1 i (mem_cons_of_mem hi)
    rw [sum_cons, prod_cons]
    nlinarith [ih h0' h1', mul_nonneg (sub_nonneg.2 (h1 a (mem_cons_self a u)))
      (sub_nonneg.2 (prod_le_one₀ h0' h1'))]

/-- For `s ≤ 1` the minimum of `s ∏ x i + ∑ (x i)⁻¹` over `(0, 1]` is at `x = 1`. -/
theorem add_card_le_mul_prod_add_sum_inv (hs : s ≤ 1) (hx : ∀ i ∈ t, 0 < x i)
    (hx1 : ∀ i ∈ t, x i ≤ 1) : s + #t ≤ s * ∏ i ∈ t, x i + ∑ i ∈ t, (x i)⁻¹ := by
  have hP1 : ∏ i ∈ t, x i ≤ 1 := prod_le_one₀ (fun i hi => (hx i hi).le) hx1
  have hw := one_sub_sum_one_sub_le_prod (fun i hi => (hx i hi).le) hx1
  have hinv : ∑ i ∈ t, (1 - x i) ≤ ∑ i ∈ t, ((x i)⁻¹ - 1) := sum_le_sum fun i hi => by
    have h0 := hx i hi
    rw [inv_eq_one_div, div_sub_one h0.ne', le_div_iff₀ h0]
    nlinarith [hx1 i hi]
  rw [sum_sub_distrib (f := fun i => (x i)⁻¹), sum_const, nsmul_eq_mul, mul_one] at hinv
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hP1)]

end Real
