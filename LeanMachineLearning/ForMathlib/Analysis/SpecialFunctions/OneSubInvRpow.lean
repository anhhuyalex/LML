/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The function `r ↦ (1 - 1 / r) ^ r`

This function is nondecreasing on `[1, ∞)` and at most `exp (-1)`. For natural exponents the bound
is Mathlib's `Real.one_sub_div_pow_le_exp_neg`. The file also has the second order bound
`(1 - x) ^ p ≤ exp (-p * (x + x ^ 2 / 2))`.
-/

public section

open Set

/-- The function `r ↦ (1 - 1 / r) ^ r` is nondecreasing on `[1, ∞)`. -/
theorem Real.monotoneOn_one_sub_inv_rpow :
    MonotoneOn (fun r : ℝ => (1 - r⁻¹) ^ r) (Ici 1) := by
  intro r hr s hs hrs
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
  have hs0 : (0 : ℝ) < s := one_pos.trans_le hs
  have hr1 : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr)
  have h := rpow_one_add_le_one_add_mul_self (s := -r⁻¹) (by linarith)
    (div_nonneg hr0.le hs0.le) ((div_le_one hs0).2 hrs)
  rw [show 1 + r / s * -r⁻¹ = 1 - s⁻¹ by field_simp; ring, ← sub_eq_add_neg] at h
  calc (1 - r⁻¹) ^ r = ((1 - r⁻¹) ^ (r / s)) ^ s := by
        rw [← Real.rpow_mul hr1, div_mul_cancel₀ _ hs0.ne']
    _ ≤ (1 - s⁻¹) ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hr1 _) h hs0.le

/-- For `r ≥ 1` the number `(1 - 1 / r) ^ r` is at most `exp (-1)`. -/
theorem Real.one_sub_inv_rpow_le_exp_neg_one {r : ℝ} (hr : 1 ≤ r) :
    (1 - r⁻¹) ^ r ≤ Real.exp (-1) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  calc (1 - r⁻¹) ^ r ≤ Real.exp (-r⁻¹) ^ r :=
        Real.rpow_le_rpow (sub_nonneg.2 (inv_le_one_of_one_le₀ hr)) (Real.one_sub_le_exp_neg _)
          hr0.le
    _ = Real.exp (-1) := by rw [← Real.exp_mul, neg_mul, inv_mul_cancel₀ hr0.ne']

/-- The second order bound `(1 - x) ^ p ≤ exp (-p * (x + x ^ 2 / 2))` for `0 ≤ x < 1`, `0 ≤ p`. -/
theorem Real.one_sub_rpow_le_exp {x p : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hp : 0 ≤ p) :
    (1 - x) ^ p ≤ Real.exp (-p * (x + x ^ 2 / 2)) := by
  have h := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hx1⟩))
  norm_num [Finset.sum_range_succ] at h
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
  nlinarith
