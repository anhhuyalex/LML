/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The binary entropy at `(1 + tanh x) / 2`

The Legendre transform of `log cosh` is the entropy function of Talagrand's Section 4.1 (A.26):
`log 2 - binEntropy ((1 + tanh x) / 2) = x * tanh x - log (cosh x)`. For every `t` in `[-1, 1]`
and every `x` one has the Fenchel--Young inequality
`x t - log cosh x ≤ log 2 - binEntropy ((1 + t) / 2)`, and equality forces `t = tanh x`.
-/

@[expose] public section

namespace Real

/-- **Legendre identity for the entropy** (Talagrand, (A.26) and (4.27)): with `t = tanh x`,
`log 2 - binEntropy ((1 + t) / 2) = x t - log cosh x`. -/
theorem log_two_sub_binEntropy_tanh (x : ℝ) :
    Real.log 2 - Real.binEntropy ((1 + Real.tanh x) / 2) =
      x * Real.tanh x - Real.log (Real.cosh x) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : (1 + Real.tanh x) / 2 = Real.exp x / (2 * Real.cosh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]
    field_simp
    ring
  have h2 : 1 - (1 + Real.tanh x) / 2 = Real.exp (-x) / (2 * Real.cosh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]
    field_simp
    ring
  have hl1 : Real.log (Real.exp x / (2 * Real.cosh x)) =
      x - (Real.log 2 + Real.log (Real.cosh x)) := by
    rw [Real.log_div (Real.exp_pos x).ne' (by positivity), Real.log_mul (by norm_num) hc.ne',
      Real.log_exp]
  have hl2 : Real.log (Real.exp (-x) / (2 * Real.cosh x)) =
      -x - (Real.log 2 + Real.log (Real.cosh x)) := by
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_mul (by norm_num) hc.ne',
      Real.log_exp]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h2, h1,
    hl1, hl2, ← h1, ← h2]
  ring

/-- **Fenchel--Young inequality for the entropy** (Talagrand, (A.26)): for `t ∈ [-1, 1]`,
`x t - log cosh x ≤ log 2 - binEntropy ((1 + t) / 2)`. -/
theorem mul_sub_log_cosh_le_log_two_sub_binEntropy {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    x * t - Real.log (Real.cosh x) ≤ Real.log 2 - Real.binEntropy ((1 + t) / 2) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hp0 : 0 ≤ (1 + t) / 2 := by linarith [(abs_le.1 ht).1]
  have hp1 : 0 ≤ 1 - (1 + t) / 2 := by linarith [(abs_le.1 ht).2]
  set p : ℝ := (1 + t) / 2 with hp
  -- the two-point Gibbs inequality `p log q - p log p ≤ q - p`
  have gibbs : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → a * Real.log b - a * Real.log a ≤ b - a := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha
    · simpa using hb.le
    · have := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this ha.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h2
      linarith
  set q : ℝ := Real.exp x / (2 * Real.cosh x) with hq
  have hq1 : 1 - q = Real.exp (-x) / (2 * Real.cosh x) := by
    rw [hq, Real.cosh_eq]
    field_simp
    ring
  have hq0 : 0 < q := by positivity
  have hq1' : 0 < 1 - q := by rw [hq1]; positivity
  have g1 := gibbs hp0 hq0
  have g2 := gibbs hp1 hq1'
  have l1 : Real.log q = x - (Real.log 2 + Real.log (Real.cosh x)) := by
    rw [hq, Real.log_div (Real.exp_pos x).ne' (by positivity),
      Real.log_mul (by norm_num) hc.ne', Real.log_exp]
  have l2 : Real.log (1 - q) = -x - (Real.log 2 + Real.log (Real.cosh x)) := by
    rw [hq1, Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_mul (by norm_num) hc.ne', Real.log_exp]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [l1] at g1
  rw [l2] at g2
  have key : x * t = x * (2 * p - 1) := by rw [hp]; ring
  linarith [key]

/-- Equality in the Fenchel--Young inequality holds only at `t = tanh x`. -/
theorem eq_tanh_of_mul_sub_log_cosh_eq {t : ℝ} (ht : |t| ≤ 1) {x : ℝ}
    (h : x * t - Real.log (Real.cosh x) = Real.log 2 - Real.binEntropy ((1 + t) / 2)) :
    t = Real.tanh x := by
  have hmax : IsMaxOn (fun y : ℝ => y * t - Real.log (Real.cosh y)) Set.univ x :=
    isMaxOn_iff.2 fun y _ => by
      rw [h]
      exact mul_sub_log_cosh_le_log_two_sub_binEntropy ht y
  have hd : HasDerivAt (fun y : ℝ => y * t - Real.log (Real.cosh y)) (t - Real.tanh x) x := by
    have := ((hasDerivAt_id' x).mul_const t).fun_sub (Real.hasDerivAt_log_cosh x)
    simpa using this
  have := (hmax.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero hd
  linarith

end Real
