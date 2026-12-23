/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.ProdSubProd
public import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Exponential approximation to a product of survival factors

For probabilities `p i` in the unit interval, replacing the product of `1 - p i` by the
exponential of the negative sum costs at most half the sum of squares. The estimate also
allows the field to use a larger set and different probabilities.

## Main results

* `Real.abs_prod_one_sub_sub_exp_neg_sum_le`: the quadratic error for a common index set.
* `Real.abs_prod_one_sub_sub_exp_neg_sum_le_of_subset`: the error with changed probabilities and
  extra indices in the exponential.
-/

@[expose] public section

open Finset

namespace Real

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
  have hlow : 1 - p i ≤ exp (-p i) := by
    simpa [sub_eq_add_neg, add_comm] using add_one_le_exp (-p i)
  rw [abs_of_nonpos (sub_nonpos.2 hlow)]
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

end Real
