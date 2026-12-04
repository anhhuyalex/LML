/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The binary entropy at `(1 + tanh x) / 2`

The Legendre transform of `log cosh` is the entropy function of Talagrand's Section 4.1 (A.26):
`log 2 - binEntropy ((1 + tanh x) / 2) = x * tanh x - log (cosh x)`.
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

end Real
