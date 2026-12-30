/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The norm of a perturbed multiple of a vector

The norms of `a • x + y` and of `x` are close if `‖a‖` is close to `1` and `y` is small.

## Main results

* `abs_norm_smul_add_sub_norm_le`: for `‖a‖ ≤ 1` the two norms differ by at most
  `(1 - ‖a‖) * ‖x‖ + ‖y‖`.
-/

public section

/-- For a scalar `a` with `‖a‖ ≤ 1` the norms of `a • x + y` and `x` differ by at most
`(1 - ‖a‖) * ‖x‖ + ‖y‖`. -/
theorem abs_norm_smul_add_sub_norm_le {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {a : 𝕜} (ha : ‖a‖ ≤ 1) (x y : E) :
    |‖a • x + y‖ - ‖x‖| ≤ (1 - ‖a‖) * ‖x‖ + ‖y‖ := by
  have h1 := abs_norm_sub_norm_le (a • x + y) (a • x)
  rw [add_sub_cancel_left] at h1
  have h2 : |‖a • x‖ - ‖x‖| = (1 - ‖a‖) * ‖x‖ := by
    rw [norm_smul, abs_sub_comm, ← one_sub_mul,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 ha) (norm_nonneg x))]
  linarith [abs_sub_le ‖a • x + y‖ ‖a • x‖ ‖x‖]
