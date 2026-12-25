/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The maximum of `a * log c - b * c`

## Main results

* `Real.mul_log_sub_mul_le`: `a * log c - b * c ≤ a * log (a / b) - a` for `a ≥ 0`, `b > 0` and
  `c > 0`, the value at the maximizer `c = a / b`.
-/

public section

namespace Real

/-- The function `c ↦ a * log c - b * c` is at most its value at `c = a / b`. -/
theorem mul_log_sub_mul_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a * log c - b * c ≤ a * log (a / b) - a := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using mul_nonneg hb.le hc.le
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < c / (a / b) by positivity)) ha.le
  rw [log_div hc.ne' (div_pos ha hb).ne'] at h
  have e : a * (c / (a / b) - 1) = b * c - a := by
    field_simp
  linarith [mul_sub a (log c) (log (a / b))]

end Real
