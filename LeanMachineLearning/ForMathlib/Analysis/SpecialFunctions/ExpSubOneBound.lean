/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# First and second order bounds for `exp t - 1`

These bounds hold for all real arguments. The bound `|exp a - exp b| ≤ exp M * |a - b|` for
`a, b ≤ M`, from which the first-order bounds follow, is `Real.abs_exp_sub_exp_le` of Tau Ceti.

* `Real.abs_exp_sub_exp_le_abs_sub_mul_add`: `|exp a - exp b| ≤ |a - b| * (exp a + exp b)`.
* `Real.abs_exp_sub_one_le_abs_mul_exp_abs`: `|exp t - 1| ≤ |t| * exp |t|`.
* `Real.abs_exp_sub_one_sub_le_sq_mul_exp_abs`: `|exp t - 1 - t| ≤ exp |t| / 2 * t ^ 2`.
* `Real.abs_exp_sub_one_le_abs_add_sq_mul_exp`: `|exp t - 1| ≤ |t| + exp |t| / 2 * t ^ 2`.
* `Real.sum_sum_exp_sub_one_mul_le`: the first-order bound for exponents that are sums over
  labelled disjoint blocks.
-/

public section

namespace Real

/-- `|e^a - e^b| ≤ |a - b| (e^a + e^b)`. -/
theorem abs_exp_sub_exp_le_abs_sub_mul_add (a b : ℝ) :
    |exp a - exp b| ≤ |a - b| * (exp a + exp b) := by
  refine (abs_exp_sub_exp_le (le_max_left a b) (le_max_right a b)).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases max_choice a b with h | h <;> rw [h]
  exacts [le_add_of_nonneg_right (exp_pos b).le, le_add_of_nonneg_left (exp_pos a).le]

/-- `|exp t - 1| ≤ |t| exp |t|`. -/
theorem abs_exp_sub_one_le_abs_mul_exp_abs (t : ℝ) : |exp t - 1| ≤ |t| * exp |t| := by
  simpa [mul_comm] using abs_exp_sub_exp_le (le_abs_self t) (abs_nonneg t)

/-- `|exp t - 1 - t| ≤ t² exp |t| / 2`. -/
theorem abs_exp_sub_one_sub_le_sq_mul_exp_abs (t : ℝ) :
    |exp t - 1 - t| ≤ exp |t| / 2 * t ^ 2 := by
  rw [abs_of_nonneg (by linarith [add_one_le_exp t])]
  linarith [exp_le_one_add_add_sq_div_two_mul_exp_abs t]

/-- The first-order bound of the exponential function, with an error of second order. -/
theorem abs_exp_sub_one_le_abs_add_sq_mul_exp (t : ℝ) :
    |exp t - 1| ≤ |t| + exp |t| / 2 * t ^ 2 := by
  have h := abs_add_le t (exp t - 1 - t)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (abs_exp_sub_one_sub_le_sq_mul_exp_abs t))

open Finset in
/-- **The first-order bound over labelled disjoint blocks.** Let the blocks `B j` be pairwise
disjoint, let every `j` carry a label and a number `c j`, and let `o ℓ i` be the sum of the `c j`
with label `ℓ` and `i ∈ B j`, which has at most one nonzero term. Then, for `w ≥ 0`,
`∑_ℓ ∑_i (exp (o ℓ i) - 1) w_i ≤ ∑_j c_j exp (c_j) ∑_{i ∈ B j} w_i`. -/
theorem sum_sum_exp_sub_one_mul_le {J L I : Type*} [Fintype J] [Fintype L] [DecidableEq L]
    [Fintype I] [DecidableEq I] (lab : J → L) {B : J → Finset I}
    (hB : ∀ j j', j ≠ j' → Disjoint (B j) (B j')) (c : J → ℝ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ ℓ, ∑ i, (exp (∑ j ∈ univ.filter (lab · = ℓ), if i ∈ B j then c j else 0) - 1) * w i ≤
      ∑ j, c j * exp (c j) * ∑ i ∈ B j, w i := by
  have h (ℓ : L) (i : I) : exp (∑ j ∈ univ.filter (lab · = ℓ), if i ∈ B j then c j else 0) - 1 ≤
      ∑ j ∈ univ.filter (lab · = ℓ), if i ∈ B j then c j * exp (c j) else 0 := by
    by_cases h : ∃ j ∈ univ.filter (lab · = ℓ), i ∈ B j
    · obtain ⟨k, hk, hi⟩ := h
      have h0 (j : J) (hj : j ≠ k) : i ∉ B j := fun hi' => disjoint_left.1 (hB j k hj) hi' hi
      rw [sum_eq_single_of_mem k hk fun j _ hj => ite_eq_right (h0 j hj),
        sum_eq_single_of_mem k hk fun j _ hj => ite_eq_right (h0 j hj),
        ite_eq_left hi, ite_eq_left hi]
      have h2 : exp (c k) * exp (-c k) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      nlinarith [add_one_le_exp (-c k), exp_pos (c k)]
    · push Not at h
      rw [sum_eq_zero fun j hj => ite_eq_right (h j hj),
        sum_eq_zero fun j hj => ite_eq_right (h j hj), exp_zero, sub_self]
  calc ∑ ℓ, ∑ i, (exp (∑ j ∈ univ.filter (lab · = ℓ), if i ∈ B j then c j else 0) - 1) * w i
      ≤ ∑ ℓ, ∑ i, (∑ j ∈ univ.filter (lab · = ℓ), if i ∈ B j then c j * exp (c j) else 0) * w i :=
        sum_le_sum fun ℓ _ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h ℓ i) (hw i)
    _ = ∑ ℓ, ∑ j ∈ univ.filter (lab · = ℓ), ∑ i, (if i ∈ B j then c j * exp (c j) else 0) * w i :=
        sum_congr rfl fun ℓ _ => by simp only [sum_mul]; exact sum_comm
    _ = ∑ j, c j * exp (c j) * ∑ i ∈ B j, w i := by
        rw [sum_fiberwise]
        simp [ite_mul, sum_ite_mem, mul_sum]

end Real
