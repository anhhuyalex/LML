/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `(1 + g) ^ s → exp t` when `g → 0` and `s g → t`

Mathlib has this limit when the exponent is the variable of the limit itself
(`Real.tendsto_one_add_rpow_exp_of_tendsto`), and Tau Ceti for natural numbers which tend to
infinity (`Real.tendsto_one_add_pow_exp_of_tendsto_mul`). Here the exponents are any natural
numbers, along any filter; they may stay bounded.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

/-- If `g → 0` and `s g → t` then `(1 + g) ^ s → exp t`. -/
theorem tendsto_one_add_pow_exp_of_tendsto_zero {α : Type*} {l : Filter α} {g : α → ℝ}
    {s : α → ℕ} {t : ℝ} (hg : Tendsto g l (𝓝 0)) (hsg : Tendsto (fun x => s x * g x) l (𝓝 t)) :
    Tendsto (fun x => (1 + g x) ^ s x) l (𝓝 (exp t)) := by
  have hpos : ∀ᶠ x in l, 0 < 1 + g x := by
    filter_upwards [hg.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with x hx
    linarith
  have hlow : Tendsto (fun x => s x * g x / (1 + g x)) l (𝓝 t) := by
    have h := hsg.div (hg.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rwa [add_zero, div_one] at h
  have hlog : Tendsto (fun x => s x * log (1 + g x)) l (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hsg ?_ ?_
    all_goals filter_upwards [hpos] with x hx
    · rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos hx)
      field_simp
      ring
    · exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hx).trans_eq (by ring))
        (Nat.cast_nonneg _)
  refine ((continuous_exp.tendsto t).comp hlog).congr' ?_
  filter_upwards [hpos] with x hx
  rw [Function.comp_apply, exp_natCast_mul, exp_log hx]

end Real
