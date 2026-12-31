/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.Normed.Ring.ProdSubProd
public import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Exponential approximation to a product of survival factors

For probabilities `p i` in the unit interval, replacing the product of `1 - p i` by the
exponential of the negative sum costs at most half the sum of squares. The estimate also
allows the field to use a larger set and different probabilities.

## Main results

* `Real.prod_one_sub_le_exp_neg_sum`: the product is at most the exponential, if each `p i ≤ 1`.
* `Real.abs_prod_one_sub_sub_exp_neg_sum_le`: the quadratic error for a common index set.
* `Real.abs_prod_one_sub_sub_exp_neg_sum_le_of_subset`: the error with changed probabilities and
  extra indices in the exponential.
* `Real.abs_neg_sum_log_one_sub_sub_sum_le`: the logarithmic form, for small probabilities with an
  exceptional set of indices left out of the logarithms.
-/

@[expose] public section

open Finset

namespace Real

/-- `∏ i, (1 - p i) ≤ exp (-∑ i, p i)` if `p i ≤ 1` for all `i`. No lower bound on `p i` is
needed; `Real.prod_one_add_le_exp_sum` is the case `p i ≤ 0`. -/
theorem prod_one_sub_le_exp_neg_sum {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ≤ 1) : ∏ i ∈ s, (1 - p i) ≤ exp (-∑ i ∈ s, p i) := by
  rw [← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun i hi => sub_nonneg.2 (hp i hi)) fun i _ => one_sub_le_exp_neg _

/-- The error of replacing a finite product of `1 - p i` by the exponential of the negative
sum is bounded by the sum of the quadratic Taylor errors. -/
theorem abs_prod_one_sub_sub_exp_neg_sum_le {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 1) :
    |(∏ i ∈ s, (1 - p i)) - exp (-(∑ i ∈ s, p i))| ≤ ∑ i ∈ s, p i ^ 2 / 2 := by
  rw [← sum_neg_distrib, exp_sum]
  have h := TauCeti.abs_prod_sub_prod_le_sum_abs_sub s
    (a := fun i => 1 - p i) (b := fun i => exp (-p i))
    (fun i hi => by rw [abs_of_nonneg (sub_nonneg.2 (hp i hi).2)]; linarith [(hp i hi).1])
    (fun i hi => by
      rw [abs_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (neg_nonpos.2 (hp i hi).1))
  refine h.trans (sum_le_sum fun i hi => ?_)
  rw [abs_of_nonpos (sub_nonpos.2 (one_sub_le_exp_neg (p i)))]
  linarith only [exp_le_one_add_add_sq_div_two_of_nonpos (neg_nonpos.2 (hp i hi).1),
    show (-p i) ^ 2 = p i ^ 2 by rw [neg_sq]]

/-- If the exponential uses a larger set and changed factors, add the error on the original
set and the mass of the newly included indices. -/
theorem abs_prod_one_sub_sub_exp_neg_sum_le_of_subset {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) {p q : ι → ℝ} (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 1)
    (hq : ∀ i ∈ t, 0 ≤ q i) :
    |(∏ i ∈ s, (1 - p i)) - exp (-(∑ i ∈ t, q i))| ≤
      (∑ i ∈ s, p i ^ 2 / 2) + (∑ i ∈ s, |p i - q i|) + ∑ i ∈ t \ s, q i := by
  have hp0 : 0 ≤ ∑ i ∈ s, p i := sum_nonneg fun i hi => (hp i hi).1
  have hq0 : 0 ≤ ∑ i ∈ t, q i := sum_nonneg hq
  have hexp := abs_exp_sub_exp_le (neg_nonpos.2 hp0) (neg_nonpos.2 hq0)
  rw [exp_zero, one_mul, neg_sub_neg, abs_sub_comm (∑ i ∈ t, q i) (∑ i ∈ s, p i)] at hexp
  have hsum :
      |(∑ i ∈ s, p i) - ∑ i ∈ t, q i| ≤ (∑ i ∈ s, |p i - q i|) + ∑ i ∈ t \ s, q i := by
    rw [← sum_sdiff hst (f := q), add_comm (∑ i ∈ t \ s, q i), ← sub_sub, ← sum_sub_distrib]
    calc
      _ ≤ |∑ i ∈ s, (p i - q i)| + |∑ i ∈ t \ s, q i| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (sum_nonneg fun i hi => hq i (mem_sdiff.mp hi).1)]
        exact add_le_add (abs_sum_le_sum_abs (fun i => p i - q i) s) le_rfl
  calc
    _ ≤ |(∏ i ∈ s, (1 - p i)) - exp (-(∑ i ∈ s, p i))| +
        |exp (-(∑ i ∈ s, p i)) - exp (-(∑ i ∈ t, q i))| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add (abs_prod_one_sub_sub_exp_neg_sum_le hp) (hexp.trans hsum)

/-- For probabilities at most `δ < 1`, the sum of `-log (1 - p i)` outside an exceptional set `e`
is the sum of all `p i` up to the quadratic Taylor errors and `δ` for each exceptional index. -/
theorem abs_neg_sum_log_one_sub_sub_sum_le {ι : Type*} [DecidableEq ι] (s e : Finset ι)
    {p : ι → ℝ} {δ : ℝ} (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 δ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    |-(∑ i ∈ s \ e, log (1 - p i)) - ∑ i ∈ s, p i| ≤ #s * (δ ^ 2 / (1 - δ)) + #e * δ := by
  have hrem (i : ι) (hi : i ∈ s) : |p i + log (1 - p i)| ≤ δ ^ 2 / (1 - δ) := by
    have h0 := (hp i hi).1
    have hlt : |p i| < 1 := by
      rw [abs_of_nonneg h0]
      exact (hp i hi).2.trans_lt hδ
    have h := abs_log_sub_add_sum_range_le hlt 1
    simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
      abs_of_nonneg h0] at h
    exact h.trans (div_le_div₀ (sq_nonneg δ) (pow_le_pow_left₀ h0 (hp i hi).2 2)
      (sub_pos.2 hδ) (sub_le_sub_left (hp i hi).2 1))
  have hsplit : -(∑ i ∈ s \ e, log (1 - p i)) - ∑ i ∈ s, p i =
      -(∑ i ∈ s \ e, (p i + log (1 - p i))) - ∑ i ∈ s ∩ e, p i := by
    rw [← sum_inter_add_sum_sdiff s e p, sum_add_distrib]
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_card_nsmul _ _ _ fun i hi => hrem i (mem_sdiff.1 hi).1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card sdiff_subset))
      (div_nonneg (sq_nonneg δ) (sub_pos.2 hδ).le)
  · rw [abs_of_nonneg (sum_nonneg fun i hi => (hp i (mem_inter.1 hi).1).1)]
    refine (sum_le_card_nsmul _ _ _ fun i hi => (hp i (mem_inter.1 hi).1).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card inter_subset_right)) hδ0

end Real
