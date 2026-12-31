/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Bounds near zero for the hyperbolic tangent and for `log cosh`

The first terms of the Taylor series at `0` are lower bounds: `x - x³ / 3 < tanh x` for `x > 0`, and
`x² / 2 - x⁴ / 12 ≤ log cosh x` for every `x`, with equality only at `0`. One more term gives the
upper bounds `tanh x < x - x³ / 3 + 2 x⁵ / 15` for `x > 0` and
`log cosh x ≤ x² / 2 - x⁴ / 12 + x⁶ / 45` for every `x`. The upper bound
`log cosh x ≤ x² / 2` gives the limit of `|t|⁻¹ log cosh (t y)` as `t → 0`.

## Main results

* `Real.sub_pow_three_div_three_lt_tanh`, `Real.tanh_lt_sub_pow_three_add_pow_five`: the bounds of
  the hyperbolic tangent.
* `Real.sq_half_sub_pow_four_lt_log_cosh`, `Real.sq_half_sub_pow_four_le_log_cosh`,
  `Real.log_cosh_le_sq_half_sub_pow_four_add_pow_six`: the bounds of `log cosh`.
* `Real.abs_inv_abs_mul_log_cosh_mul_le_abs`, `Real.tendsto_inv_abs_mul_log_cosh_mul_nhds_zero`: the
  functions `|t|⁻¹ log cosh (t y)` are bounded by `|y|` and tend to `0` as `t → 0`.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-- **The Taylor lower bound of the hyperbolic tangent:** `x - x³ / 3 < tanh x` for `x > 0`. -/
theorem sub_pow_three_div_three_lt_tanh {x : ℝ} (hx : 0 < x) : x - x ^ 3 / 3 < tanh x := by
  have h (y : ℝ) : HasDerivAt (fun y => tanh y - (y - y ^ 3 / 3)) (y ^ 2 - tanh y ^ 2) y := by
    refine ((hasDerivAt_tanh_one_sub_sq y).sub ((hasDerivAt_id y).sub
      (((hasDerivAt_id y).pow 3).div_const 3))).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
    ring
  have hm : StrictMonoOn (fun y => tanh y - (y - y ^ 3 / 3)) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => (h y).hasDerivWithinAt)
        fun y hy => sub_pos.2 (sq_lt_sq.2 (abs_tanh_lt_abs (ne_of_gt (interior_Ici.subset hy))))
  have := hm self_mem_Ici hx.le hx
  simp only [tanh_zero] at this
  linarith

/-- **The Taylor lower bound of `log cosh`:** `x² / 2 - x⁴ / 12 < log cosh x` for `x ≠ 0`. -/
theorem sq_half_sub_pow_four_lt_log_cosh {x : ℝ} (hx : x ≠ 0) :
    x ^ 2 / 2 - x ^ 4 / 12 < log (cosh x) := by
  have h (y : ℝ) : HasDerivAt (fun y => log (cosh y) - (y ^ 2 / 2 - y ^ 4 / 12))
      (tanh y - (y - y ^ 3 / 3)) y := by
    refine ((hasDerivAt_log_cosh y).sub ((((hasDerivAt_id y).pow 2).div_const 2).sub
      (((hasDerivAt_id y).pow 4).div_const 12))).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one, pow_one]
    ring
  have hm : StrictMonoOn (fun y => log (cosh y) - (y ^ 2 / 2 - y ^ 4 / 12)) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => (h y).hasDerivWithinAt)
        fun y hy => sub_pos.2 (sub_pow_three_div_three_lt_tanh (interior_Ici.subset hy))
  have := hm self_mem_Ici (mem_Ici.2 (abs_nonneg x)) (abs_pos.2 hx)
  simp only [cosh_zero, log_one, cosh_abs, sq_abs, (show Even 4 by decide).pow_abs] at this
  linarith

/-- **The Taylor lower bound of `log cosh`:** `x² / 2 - x⁴ / 12 ≤ log cosh x` for every `x`. -/
theorem sq_half_sub_pow_four_le_log_cosh (x : ℝ) : x ^ 2 / 2 - x ^ 4 / 12 ≤ log (cosh x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (sq_half_sub_pow_four_lt_log_cosh hx).le

/-- **The Taylor upper bound of the hyperbolic tangent:** `tanh x < x - x³ / 3 + 2 x⁵ / 15` for
`x > 0`. -/
theorem tanh_lt_sub_pow_three_add_pow_five {x : ℝ} (hx : 0 < x) :
    tanh x < x - x ^ 3 / 3 + 2 / 15 * x ^ 5 := by
  have h (y : ℝ) : HasDerivAt (fun y => y - y ^ 3 / 3 + 2 / 15 * y ^ 5 - tanh y)
      (tanh y ^ 2 - (y ^ 2 - 2 / 3 * y ^ 4)) y := by
    refine ((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 3)).add
      (((hasDerivAt_id y).pow 5).const_mul (2 / 15))).sub
        (hasDerivAt_tanh_one_sub_sq y)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
    ring
  have hpos {y : ℝ} (hy : 0 < y) : y ^ 2 - 2 / 3 * y ^ 4 < tanh y ^ 2 := by
    rcases le_total (y ^ 2) 3 with h3 | h3
    · have h0 : 0 ≤ y - y ^ 3 / 3 := by nlinarith
      have h1 := pow_lt_pow_left₀ (sub_pow_three_div_three_lt_tanh hy) h0 two_ne_zero
      have h2 : (y - y ^ 3 / 3) ^ 2 = y ^ 2 - 2 / 3 * y ^ 4 + (y ^ 3) ^ 2 / 9 := by ring
      linarith [sq_nonneg (y ^ 3)]
    · nlinarith [sq_nonneg (tanh y), pow_pos hy 2]
  have hm : StrictMonoOn (fun y => y - y ^ 3 / 3 + 2 / 15 * y ^ 5 - tanh y) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => (h y).hasDerivWithinAt)
        fun y hy => sub_pos.2 (hpos (interior_Ici.subset hy))
  have := hm self_mem_Ici hx.le hx
  simp only [tanh_zero] at this
  linarith

/-- **The Taylor upper bound of `log cosh`:** `log cosh x ≤ x² / 2 - x⁴ / 12 + x⁶ / 45` for every
`x`. -/
theorem log_cosh_le_sq_half_sub_pow_four_add_pow_six (x : ℝ) :
    log (cosh x) ≤ x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 := by
  have h (y : ℝ) : HasDerivAt (fun y => y ^ 2 / 2 - y ^ 4 / 12 + y ^ 6 / 45 - log (cosh y))
      (y - y ^ 3 / 3 + 2 / 15 * y ^ 5 - tanh y) y := by
    refine (((((hasDerivAt_id y).pow 2).div_const 2).sub (((hasDerivAt_id y).pow 4).div_const 12)
      |>.add (((hasDerivAt_id y).pow 6).div_const 45)).sub (hasDerivAt_log_cosh y)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one, pow_one]
    ring
  have hm : MonotoneOn (fun y => y ^ 2 / 2 - y ^ 4 / 12 + y ^ 6 / 45 - log (cosh y)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => (h y).hasDerivWithinAt)
        fun y hy => sub_nonneg.2 (tanh_lt_sub_pow_three_add_pow_five (interior_Ici.subset hy)).le
  have := hm self_mem_Ici (mem_Ici.2 (abs_nonneg x)) (abs_nonneg x)
  simp only [cosh_zero, log_one, cosh_abs, sq_abs, (show Even 4 by decide).pow_abs,
    (show Even 6 by decide).pow_abs] at this
  linarith

/-- The functions `|t|⁻¹ log cosh (t y)` are bounded by `|y|`, for every `t`. -/
theorem abs_inv_abs_mul_log_cosh_mul_le_abs (t y : ℝ) :
    |(|t|⁻¹ * log (cosh (t * y)))| ≤ |y| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [abs_mul, abs_inv, abs_abs]
  rw [inv_mul_le_iff₀ (abs_pos.2 ht), ← abs_mul]
  exact abs_log_cosh_le_abs _

/-- The functions `|t|⁻¹ log cosh (t y)` tend to `0` as `t → 0`. -/
theorem tendsto_inv_abs_mul_log_cosh_mul_nhds_zero (y : ℝ) :
    Tendsto (fun t : ℝ => |t|⁻¹ * log (cosh (t * y))) (𝓝 0) (𝓝 0) := by
  refine squeeze_zero (g := fun t => |t| * (y ^ 2 / 2)) (fun t => mul_nonneg
    (inv_nonneg.2 (abs_nonneg t)) (log_cosh_nonneg _)) (fun t => ?_)
    ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp))
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [inv_mul_le_iff₀ (abs_pos.2 ht), log_le_iff_le_exp (cosh_pos _)]
  refine (cosh_le_exp_half_sq _).trans_eq (congrArg exp ?_)
  rw [← mul_assoc, abs_mul_abs_self]
  ring

end Real
