/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The function `x * log x` is Hölder continuous

On a bounded interval `[0, K]` the function `x * log x` is Hölder continuous with exponent `1 / 2`.
It is not Lipschitz continuous, since its derivative is not bounded near zero.

## Main results

* `Real.abs_mul_log_sub_mul_log_le`: the Hölder bound.
-/

public section

namespace Real

/-- The function `-x * log x` is at most `√x` for `x ≥ 0`. -/
theorem neg_mul_log_le_sqrt {x : ℝ} (hx : 0 ≤ x) : -(x * log x) ≤ √x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h3 : 0 < √x := sqrt_pos.2 hx
  have h2 : √x * √x = x := mul_self_sqrt hx.le
  have h1 := one_sub_inv_le_log_of_pos (mul_pos (exp_pos 1) h3)
  rw [log_mul (exp_pos 1).ne' h3.ne', log_exp, log_sqrt hx.le] at h1
  rw [sub_le_iff_le_add, add_assoc, le_add_iff_nonneg_right] at h1
  have h4 := mul_nonneg (by positivity : 0 ≤ 2 * x) h1
  have h5 : 2 * x * (exp 1 * √x)⁻¹ = 2 / exp 1 * √x := by
    nth_rw 1 [← h2]
    field_simp
  have h6 : 2 / exp 1 ≤ 1 := (div_le_one (exp_pos 1)).2 (by linarith [exp_one_gt_d9])
  have h7 := mul_le_mul_of_nonneg_right h6 h3.le
  linarith [mul_add (2 * x) (log x / 2) (exp 1 * √x)⁻¹]

/-- **The function `x * log x` is Hölder continuous with exponent `1 / 2`** on `[0, K]`, for
`K ≥ 1`. -/
theorem abs_mul_log_sub_mul_log_le {K x y : ℝ} (hK : 1 ≤ K) (hx : x ∈ Set.Icc 0 K)
    (hy : y ∈ Set.Icc 0 K) : |x * log x - y * log y| ≤ (1 + √K * (1 + log K)) * √|x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have hK0 : 0 ≤ log K := log_nonneg hK
  have hd : 0 ≤ x - y := sub_nonneg.2 hxy
  have hdK : √(x - y) ≤ √K := sqrt_le_sqrt (by linarith [hx.2, hy.1])
  have hs := sqrt_nonneg (x - y)
  rw [abs_of_nonneg hd, add_mul, one_mul]
  refine abs_le.2 ⟨?_, ?_⟩
  · -- the function `x * log x` is superadditive
    have h1 : y * log y ≤ y * log x := by
      rcases hy.1.eq_or_lt with rfl | h0
      · simp
      · exact mul_le_mul_of_nonneg_left (log_le_log h0 hxy) hy.1
    have h2 : (x - y) * log (x - y) ≤ (x - y) * log x := by
      rcases hd.eq_or_lt with h0 | h0
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (log_le_log h0 (by linarith [hy.1])) hd
    have h3 : 0 ≤ √K * (1 + log K) * √(x - y) := by positivity
    linarith [neg_mul_log_le_sqrt hd]
  · -- the slope is at most `1 + log K`
    have h1 : x * log x - y * log y ≤ (x - y) * (1 + log K) := by
      rcases hy.1.eq_or_lt with rfl | h0
      · rcases hx.1.eq_or_lt with rfl | h0
        · simp
        · simp only [zero_mul, sub_zero]
          exact mul_le_mul_of_nonneg_left (by linarith [log_le_log h0 hx.2]) hx.1
      · have hx0 := h0.trans_le hxy
        have h2 := one_sub_inv_le_log_of_pos (div_pos h0 hx0)
        rw [log_div h0.ne' hx0.ne', inv_div] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hy.1
        have h4 : y * (1 - x / y) = y - x := by field_simp
        have h5 := mul_le_mul_of_nonneg_left (log_le_log hx0 hx.2) hd
        linarith
    have h2 : x - y ≤ √K * √(x - y) :=
      (mul_self_sqrt hd).symm.trans_le (mul_le_mul_of_nonneg_right hdK hs)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + log K)
    linarith [mul_right_comm (√K) (1 + log K) √(x - y)]

end Real
