/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The state evolution fixed point of ridge regression

For sampling ratio `α`, noise variance `Δ`, unit signal variance and ridge penalty `l`, the fixed
point of approximate message passing has shrinkage `b = 1 / (1 + l / (α - b))`, that is
`b = (α + 1 + l - √((α + 1 + l)² - 4 α)) / 2`, and overlap `q = b² (1 + (1 + q - 2 b + Δ) / α)`
(Krzakala–Zdeborová, (12.161)–(12.162)). We solve for the estimation error `E = 1 + q - 2 b` and
take the ridgeless limit: the shrinkage tends to `min α 1` as `l → 0`, and the errors converge
along any shrinkage with that limit.

The limits correct two formulas of the notes: for `α < 1`, `E = 1 - α + α Δ / (1 - α)`, so the
generalization error is `1 - α + Δ / (1 - α)` (not (12.163)); for `α > 1` it is `Δ α / (α - 1)`
(the sign in (12.164) is wrong).

## Main results

* `RidgeStateEvolution.root_eq`: the root solves the self-consistent equation.
* `RidgeStateEvolution.error_eq`: the error as a function of the shrinkage.
* `RidgeStateEvolution.tendsto_error`, `RidgeStateEvolution.tendsto_trainingError`: the
  ridgeless limits.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace RidgeStateEvolution

variable {α Δ : ℝ}

/-- The smaller root solves `b = 1 / (1 + l / (α - b))`, and lies below `α`. -/
theorem root_eq {l b : ℝ} (hα : 0 < α) (hl : 0 < l)
    (hb : b = (α + 1 + l - √((α + 1 + l) ^ 2 - 4 * α)) / 2) :
    b < α ∧ b = (1 + l / (α - b))⁻¹ := by
  have hD : (α - 1 - l) ^ 2 < (α + 1 + l) ^ 2 - 4 * α := by
    nlinarith [mul_pos hα hl]
  have hsq := sq_sqrt ((sq_nonneg _).trans hD.le)
  have hlt : b < α := by
    have := abs_lt_of_sq_lt_sq (hsq.symm ▸ hD) (sqrt_nonneg _)
    rw [hb]
    linarith [neg_abs_le (α - 1 - l)]
  have hquad : b ^ 2 - (α + 1 + l) * b + α = 0 := by
    rw [hb]
    linear_combination hsq / 4
  refine ⟨hlt, ?_⟩
  have hsub : α - b ≠ 0 := (sub_pos.2 hlt).ne'
  have hsum : α - b + l ≠ 0 := (add_pos (sub_pos.2 hlt) hl).ne'
  rw [one_add_div hsub, inv_div, eq_div_iff hsum]
  linear_combination -hquad

/-- **The estimation error at the fixed point** with shrinkage `b`. -/
theorem error_eq {b q : ℝ} (hα : α ≠ 0) (hb : α - b ^ 2 ≠ 0)
    (hq : q = b ^ 2 * (1 + (1 + q - 2 * b + Δ) / α)) :
    1 + q - 2 * b = (α * (1 - b) ^ 2 + b ^ 2 * Δ) / (α - b ^ 2) := by
  rw [eq_div_iff hb]
  field_simp at hq
  linear_combination hq

/-- As the penalty vanishes the shrinkage tends to `min α 1`. -/
theorem tendsto_root (α : ℝ) :
    Tendsto (fun l => (α + 1 + l - √((α + 1 + l) ^ 2 - 4 * α)) / 2) (𝓝 0) (𝓝 (min α 1)) := by
  have hc : Continuous fun l => (α + 1 + l - √((α + 1 + l) ^ 2 - 4 * α)) / 2 := by fun_prop
  convert hc.tendsto 0 using 2
  rw [add_zero, show (α + 1) ^ 2 - 4 * α = (α - 1) ^ 2 by ring, sqrt_sq_eq_abs]
  rcases le_total α 1 with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

variable {X : Type*} {f : Filter X} {b : X → ℝ}

/-- **The ridgeless estimation error**, the double descent curve: the limit of the error along any
shrinkage tending to `min α 1`, for instance the root of `tendsto_root`. -/
theorem tendsto_error (hα : 0 < α) (hα1 : α ≠ 1) (hb : Tendsto b f (𝓝 (min α 1))) :
    Tendsto (fun x => (α * (1 - b x) ^ 2 + b x ^ 2 * Δ) / (α - b x ^ 2)) f
      (𝓝 (if α < 1 then 1 - α + α * Δ / (1 - α) else Δ / (α - 1))) := by
  have hne : α - min α 1 ^ 2 ≠ 0 := by
    rcases lt_or_gt_of_ne hα1 with h | h
    · rw [min_eq_left h.le]
      exact (sub_pos.2 (by nlinarith)).ne'
    · rw [min_eq_right h.le, one_pow]
      exact (sub_pos.2 h).ne'
  have hlim : (α * (1 - min α 1) ^ 2 + min α 1 ^ 2 * Δ) / (α - min α 1 ^ 2) =
      if α < 1 then 1 - α + α * Δ / (1 - α) else Δ / (α - 1) := by
    split_ifs with h
    · rw [min_eq_left h.le] at hne ⊢
      have h1 : 1 - α ≠ 0 := (sub_pos.2 h).ne'
      field_simp
    · rw [min_eq_right (not_lt.1 h), sub_self]
      ring
  rw [← hlim]
  exact ((((hb.const_sub 1).pow 2).const_mul α).add ((hb.pow 2).mul_const Δ)).div
    ((hb.pow 2).const_sub α) hne

/-- **The ridgeless training error** `(E + Δ) (1 - b / α)²`, (12.166)–(12.168). -/
theorem tendsto_trainingError (hα : 0 < α) (hα1 : α ≠ 1) (hb : Tendsto b f (𝓝 (min α 1))) :
    Tendsto (fun x => ((α * (1 - b x) ^ 2 + b x ^ 2 * Δ) / (α - b x ^ 2) + Δ) *
        (1 - b x / α) ^ 2) f (𝓝 (if α < 1 then 0 else Δ * (α - 1) / α)) := by
  have h := ((tendsto_error (Δ := Δ) hα hα1 hb).add_const Δ).mul
    (((hb.div_const α).const_sub 1).pow 2)
  convert h using 2
  split_ifs with h1
  · rw [min_eq_left h1.le, div_self hα.ne', sub_self]
    ring
  · have h2 : α - 1 ≠ 0 := sub_ne_zero.2 hα1
    rw [min_eq_right (not_lt.1 h1)]
    field_simp
    ring

end RidgeStateEvolution
