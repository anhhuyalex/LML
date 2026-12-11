/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive numbers whose normalized logarithms are close

* `Real.mul_abs_log_sub_log_le`: `m * |log a - log b| ≤ |a - b|` for `m ≤ a`, `m ≤ b` (the
  Lipschitz bound of `log` on `[m, ∞)`; statement adapted from TauCeti).
* `Real.le_exp_mul_of_abs_inv_mul_log_sub_le`: if `N⁻¹ log a` and `N⁻¹ log b` are both within `u`
  of a common center, then `a ≤ exp (2 N u) * b`.
-/

@[expose] public section

namespace Real

/-- **`log` is `m⁻¹`-Lipschitz on `[m, ∞)`.**  For every real `m` with `m ≤ a` and `m ≤ b`,
`m * |log a - log b| ≤ |a - b|` (trivial for `m ≤ 0`).  With `m = exp (-c)` this is the
`exp c`-Lipschitz bound `|log a - log b| ≤ exp c * |a - b|` on `[exp (-c), ∞)`.

Statement adapted from TauCeti (`TauCeti/Analysis/SpecialFunctions/Log/MulLog.lean`,
`mul_abs_log_sub_log_le`, commit 5bbd0c67); the proof is LML's own two-sided estimate from
`log_le_sub_one_of_pos` (TauCeti's proof goes through a longer chain of lemmas). -/
theorem mul_abs_log_sub_log_le {a b m : ℝ} (hma : m ≤ a) (hmb : m ≤ b) :
    m * |Real.log a - Real.log b| ≤ |a - b| := by
  rcases le_or_gt m 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (abs_nonneg _)).trans (abs_nonneg _)
  have ha : 0 < a := hm.trans_le hma
  have hb : 0 < b := hm.trans_le hmb
  have key : ∀ {s t : ℝ}, 0 < s → 0 < t → m ≤ t →
      m * (Real.log s - Real.log t) ≤ |s - t| := fun {s t} hs ht hmt => by
    rw [← Real.log_div hs.ne' ht.ne']
    calc m * Real.log (s / t) ≤ m * (s / t - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hs ht)) hm.le
      _ = (s - t) * (m / t) := by field_simp
      _ ≤ |s - t| * 1 :=
          mul_le_mul (le_abs_self _) ((div_le_one ht).2 hmt) (div_nonneg hm.le ht.le)
            (abs_nonneg _)
      _ = |s - t| := mul_one _
  rcases le_total (Real.log b) (Real.log a) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key ha hb hmb
  · rw [abs_of_nonpos (sub_nonpos.2 h), abs_sub_comm a b]
    have := key hb ha hma
    linarith

/-- **Two numbers with a common center for `N⁻¹ log`.** If `N > 0`, `b > 0` and both
`N⁻¹ log a` and `N⁻¹ log b` are within `u` of a number `c`, then `a ≤ exp (2 N u) * b`. No sign
condition on `a` is needed: for `a ≤ 0` the conclusion is trivial. -/
theorem le_exp_mul_of_abs_inv_mul_log_sub_le {N a b c u : ℝ} (hN : 0 < N)
    (hb : 0 < b) (hau : |N⁻¹ * Real.log a - c| ≤ u) (hbu : |N⁻¹ * Real.log b - c| ≤ u) :
    a ≤ Real.exp (2 * N * u) * b := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (by positivity)
  have h1 : Real.log a ≤ N * (c + u) := by
    have := (abs_le.1 hau).2
    rw [← inv_mul_le_iff₀ hN]; linarith
  have h2 : N * (c - u) ≤ Real.log b := by
    have := (abs_le.1 hbu).1
    rw [← le_inv_mul_iff₀ hN]; linarith
  calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
    _ ≤ Real.exp (2 * N * u + Real.log b) := Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hb]

end Real
