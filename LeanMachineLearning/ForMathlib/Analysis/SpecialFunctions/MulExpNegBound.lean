/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `β exp (-β c)` is small for large `β`

* `Real.thirty_two_mul_mul_exp_neg_le_one`: if `0 < c` and `64 ≤ β c ^ 2` then
  `32 β exp (-(β c)) ≤ 1`.
* `Real.exists_nat_forall_mul_exp_neg_lt`: `M exp (-κ M) < ε` for all large natural `M`.
-/

@[expose] public section

namespace Real

/-- If `0 < c` and `64 ≤ β c ^ 2`, then `32 β exp (-(β c)) ≤ 1`. -/
theorem thirty_two_mul_mul_exp_neg_le_one {β c : ℝ} (hc : 0 < c) (hβ : 64 ≤ β * c ^ 2) :
    32 * β * Real.exp (-(β * c)) ≤ 1 := by
  have hβ0 : 0 < β := by
    by_contra h
    nlinarith [sq_nonneg c, mul_nonneg (not_lt.1 h |> neg_nonneg.2) (sq_nonneg c)]
  have hx : 0 ≤ β * c := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [sq_nonneg (β * c)]

/-- Polynomial factors are beaten by exponentials: `M e^{-κ M} < ε` for all large `M`. -/
theorem exists_nat_forall_mul_exp_neg_lt {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → (M : ℝ) * Real.exp (-κ * M) < ε := by
  have h : Filter.Tendsto (fun M : ℕ => (M : ℝ) * Real.exp (-κ * M)) Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hκ).comp
        (tendsto_natCast_atTop_atTop :
          Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
  exact Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hε))

end Real
