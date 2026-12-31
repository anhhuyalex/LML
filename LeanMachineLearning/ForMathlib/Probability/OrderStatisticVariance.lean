/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein

/-!
# The variance of an order statistic is controlled by the spacings

Let `X₍₀₎ ≤ … ≤ X₍ₙ₋₁₎` be the order statistics of `n` independent real variables. A change of one
variable lowers `X₍ₖ₊₁₎` at most to `X₍ₖ₎`, and only the change of one of the `n - k - 1` largest
variables can lower it. So the one-sided Efron-Stein inequality bounds the variance of `X₍ₖ₊₁₎` by
`(n - k - 1) E (X₍ₖ₊₁₎ - X₍ₖ₎)²`. In the same way, the variance of `X₍ₖ₎` is at most
`(k + 1) E (X₍ₖ₊₁₎ - X₍ₖ₎)²`.

## Main results

* `ProbabilityTheory.orderStatistic_le_orderStatistic_update`: the order statistics of a tuple and
  of the tuple with one changed entry interlace.
* `ProbabilityTheory.memLp_and_variance_orderStatistic_succ_le`,
  `ProbabilityTheory.memLp_and_variance_orderStatistic_le`: the two bounds of the variance.

## References

* R. van Handel, *Probability in High Dimension*, Problem 2.4.
-/

open Finset Function MeasureTheory TauCeti

public section

namespace ProbabilityTheory

section Update

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- **Interlacing:** if one entry of a tuple changes, then each order statistic of the new tuple is
at least the previous order statistic of the old one. -/
theorem orderStatistic_le_orderStatistic_update {k : ℕ} (hk : k + 1 < n) (x : Fin n → α)
    (i : Fin n) (y : α) :
    orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x ≤ orderStatistic ⟨k + 1, hk⟩ (update x i y) := by
  set t := orderStatistic ⟨k + 1, hk⟩ (update x i y)
  have h : k + 1 < #{l | update x i y l ≤ t} := (orderStatistic_le_iff ⟨k + 1, hk⟩ _ t).1 le_rfl
  have hsub : ({l | update x i y l ≤ t} : Finset (Fin n)) ⊆
      insert i ({l | x l ≤ t} : Finset (Fin n)) := by
    intro l hl
    rcases eq_or_ne l i with rfl | hli
    · exact mem_insert_self _ _
    · simpa [hli] using hl
  have h2 := (card_le_card hsub).trans (card_insert_le _ _)
  exact (orderStatistic_le_iff _ _ _).2 (by simp only; omega)

/-- A change of an entry below an order statistic does not lower this order statistic. -/
theorem orderStatistic_le_orderStatistic_update_of_lt {j : Fin n} {x : Fin n → α} {i : Fin n}
    (h : x i < orderStatistic j x) (y : α) :
    orderStatistic j x ≤ orderStatistic j (update x i y) := by
  by_contra! hlt
  refine lt_irrefl _ ((orderStatistic_lt_iff j x _).2 <|
    ((orderStatistic_le_iff j (update x i y) _).1 le_rfl).trans_le (card_le_card fun l hl ↦ ?_))
  simp only [mem_filter, mem_univ, true_and] at hl ⊢
  rcases eq_or_ne l i with rfl | hli
  · exact h
  · rw [update_of_ne hli] at hl
    exact hl.trans_lt hlt

/-- A change of an entry above an order statistic does not raise this order statistic. -/
theorem orderStatistic_update_le_orderStatistic_of_lt {j : Fin n} {x : Fin n → α} {i : Fin n}
    (h : orderStatistic j x < x i) (y : α) :
    orderStatistic j (update x i y) ≤ orderStatistic j x := by
  refine (orderStatistic_le_iff j _ _).2 <|
    ((orderStatistic_le_iff j x _).1 le_rfl).trans_le (card_le_card fun l hl ↦ ?_)
  simp only [mem_filter, mem_univ, true_and] at hl ⊢
  rcases eq_or_ne l i with rfl | hli
  · exact absurd h hl.not_gt
  · rwa [update_of_ne hli]

end Update

variable {n k : ℕ}

/-- The sum of the squared drops of an order statistic, when single entries change. -/
private theorem sum_sq_max_orderStatistic_sub_le (hk : k + 1 < n) (x y : Fin n → ℝ) :
    ∑ i, max (orderStatistic ⟨k + 1, hk⟩ x - orderStatistic ⟨k + 1, hk⟩ (update x i (y i))) 0 ^ 2 ≤
      (n - (k + 1) : ℝ) * (orderStatistic ⟨k + 1, hk⟩ x -
        orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2 := by
  set a := orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x
  set b := orderStatistic ⟨k + 1, hk⟩ x
  have hab : a ≤ b := by
    simpa only [update_eq_self] using
      orderStatistic_le_orderStatistic_update hk x ⟨k + 1, hk⟩ (x ⟨k + 1, hk⟩)
  have h1 (i : Fin n) : max (b - orderStatistic ⟨k + 1, hk⟩ (update x i (y i))) 0 ^ 2 ≤
      if x i < b then 0 else (b - a) ^ 2 := by
    split_ifs with hi
    · rw [max_eq_right (sub_nonpos.2 (orderStatistic_le_orderStatistic_update_of_lt hi _))]
      simp
    · gcongr
      exact max_le (sub_le_sub_left (orderStatistic_le_orderStatistic_update hk x i _) _)
        (sub_nonneg.2 hab)
  refine (sum_le_sum fun i _ ↦ h1 i).trans ?_
  have h2 := card_filter_add_card_filter_not (s := univ) fun i ↦ x i < b
  rw [card_univ, Fintype.card_fin] at h2
  rw [sum_ite, sum_const_zero, zero_add]
  rw [sum_const, nsmul_eq_mul]
  rcases hab.eq_or_lt with hab | hab
  · simp [hab]
  · have h3 : k < #{i | x i < b} := (orderStatistic_lt_iff _ _ _).1 hab
    gcongr
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : #{i | ¬x i < b} + (k + 1) ≤ n)

/-- The sum of the squared rises of an order statistic, when single entries change. -/
private theorem sum_sq_max_orderStatistic_update_sub_le (hk : k + 1 < n) (x y : Fin n → ℝ) :
    ∑ i, max (orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ (update x i (y i)) -
        orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) 0 ^ 2 ≤
      (k + 1 : ℝ) * (orderStatistic ⟨k + 1, hk⟩ x -
        orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2 := by
  set a := orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x
  set b := orderStatistic ⟨k + 1, hk⟩ x
  have hle (i : Fin n) (z : ℝ) :
      orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ (update x i z) ≤ b := by
    simpa only [update_idem, update_eq_self] using
      orderStatistic_le_orderStatistic_update hk (update x i z) i (x i)
  have hab : a ≤ b := by
    simpa only [update_eq_self] using hle ⟨k + 1, hk⟩ (x ⟨k + 1, hk⟩)
  have h1 (i : Fin n) :
      max (orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ (update x i (y i)) - a) 0 ^ 2 ≤
        if x i ≤ a then (b - a) ^ 2 else 0 := by
    split_ifs with hi
    · gcongr
      exact max_le (sub_le_sub_right (hle i _) _) (sub_nonneg.2 hab)
    · rw [max_eq_right (sub_nonpos.2
        (orderStatistic_update_le_orderStatistic_of_lt (not_le.1 hi) _))]
      simp
  refine (sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [sum_ite, sum_const_zero, add_zero]
  rw [sum_const, nsmul_eq_mul]
  rcases hab.eq_or_lt with hab | hab
  · simp [hab]
  · have h3 : ¬k + 1 < #{i | x i ≤ a} := fun h ↦
      hab.not_ge ((orderStatistic_le_iff ⟨k + 1, hk⟩ _ _).2 h)
    gcongr
    exact_mod_cast not_lt.1 h3

variable (P : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]

/-- **The variance of an order statistic and the spacing below it:** for `n` independent
variables, `Var X₍ₖ₊₁₎ ≤ (n - (k + 1)) E (X₍ₖ₊₁₎ - X₍ₖ₎)²`. Positions are counted from `0` for the
smallest variable. -/
theorem memLp_and_variance_orderStatistic_succ_le (hk : k + 1 < n)
    (h : Integrable (fun x ↦ (orderStatistic ⟨k + 1, hk⟩ x -
      orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2) (Measure.pi P)) :
    MemLp (orderStatistic ⟨k + 1, hk⟩) 2 (Measure.pi P) ∧
      Var[orderStatistic ⟨k + 1, hk⟩; Measure.pi P] ≤ (n - (k + 1)) *
        ∫ x, (orderStatistic ⟨k + 1, hk⟩ x -
          orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2 ∂Measure.pi P := by
  rw [← integral_const_mul]
  exact memLp_and_variance_pi_le_integral_of_sum_sq_max_le (measurable_orderStatistic _)
    (h.const_mul _)
    (ae_of_all _ fun x ↦ ae_of_all _ fun y ↦ sum_sq_max_orderStatistic_sub_le hk x y)

/-- **The variance of an order statistic and the spacing above it:** for `n` independent
variables, `Var X₍ₖ₎ ≤ (k + 1) E (X₍ₖ₊₁₎ - X₍ₖ₎)²`. Positions are counted from `0` for the smallest
variable. -/
theorem memLp_and_variance_orderStatistic_le (hk : k + 1 < n)
    (h : Integrable (fun x ↦ (orderStatistic ⟨k + 1, hk⟩ x -
      orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2) (Measure.pi P)) :
    MemLp (orderStatistic ⟨k, k.lt_succ_self.trans hk⟩) 2 (Measure.pi P) ∧
      Var[orderStatistic ⟨k, k.lt_succ_self.trans hk⟩; Measure.pi P] ≤ (k + 1) *
        ∫ x, (orderStatistic ⟨k + 1, hk⟩ x -
          orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2 ∂Measure.pi P := by
  rw [← integral_const_mul]
  have h1 := memLp_and_variance_pi_le_integral_of_sum_sq_max_le (P := P)
    (measurable_orderStatistic (α := ℝ) ⟨k, k.lt_succ_self.trans hk⟩).neg (h.const_mul (k + 1 : ℝ))
    (ae_of_all _ fun x ↦ ae_of_all _ fun y ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg] using sum_sq_max_orderStatistic_update_sub_le hk x y)
  rwa [memLp_neg_iff, variance_neg] at h1

end ProbabilityTheory
