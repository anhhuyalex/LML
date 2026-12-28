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
# Lower bounds for the hyperbolic tangent and for `log cosh`

The first terms of the Taylor series at `0` are lower bounds: `x - x³ / 3 ≤ tanh x` for `x ≥ 0`, and
`x² / 2 - x⁴ / 12 ≤ log cosh x` for every `x`.

## Main results

* `Real.sub_pow_three_div_three_le_tanh`: the bound of the hyperbolic tangent.
* `Real.sq_half_sub_pow_four_le_log_cosh`: the bound of `log cosh`.
-/

@[expose] public section

open Set

namespace Real

/-- **The Taylor lower bound of the hyperbolic tangent:** `x - x³ / 3 ≤ tanh x` for `x ≥ 0`. -/
theorem sub_pow_three_div_three_le_tanh {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ tanh x := by
  have h (y : ℝ) : HasDerivAt (fun y => tanh y - (y - y ^ 3 / 3)) (y ^ 2 - tanh y ^ 2) y := by
    refine ((hasDerivAt_tanh_one_sub_sq y).sub ((hasDerivAt_id y).sub
      (((hasDerivAt_id y).pow 3).div_const 3))).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
    ring
  have hm : MonotoneOn (fun y => tanh y - (y - y ^ 3 / 3)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => (h y).hasDerivWithinAt)
        fun y _ => sub_nonneg.2 (sq_le_sq.2 (abs_tanh_le_abs y))
  have := hm self_mem_Ici (mem_Ici.2 hx) hx
  simp only [tanh_zero] at this
  linarith

/-- **The Taylor lower bound of `log cosh`:** `x² / 2 - x⁴ / 12 ≤ log cosh x` for every `x`. -/
theorem sq_half_sub_pow_four_le_log_cosh (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 12 ≤ log (cosh x) := by
  have h (y : ℝ) : HasDerivAt (fun y => log (cosh y) - (y ^ 2 / 2 - y ^ 4 / 12))
      (tanh y - (y - y ^ 3 / 3)) y := by
    refine ((hasDerivAt_log_cosh y).sub ((((hasDerivAt_id y).pow 2).div_const 2).sub
      (((hasDerivAt_id y).pow 4).div_const 12))).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one, pow_one]
    ring
  have hm : MonotoneOn (fun y => log (cosh y) - (y ^ 2 / 2 - y ^ 4 / 12)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => (h y).hasDerivWithinAt)
        fun y hy => sub_nonneg.2 (sub_pow_three_div_three_le_tanh (interior_subset hy))
  have := hm self_mem_Ici (mem_Ici.2 (abs_nonneg x)) (abs_nonneg x)
  simp only [cosh_zero, log_one, cosh_abs, sq_abs, (show Even 4 by decide).pow_abs] at this
  linarith

end Real
