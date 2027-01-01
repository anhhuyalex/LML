/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The square root of the logarithm of an extended nonnegative number

Entropy integrals contain `√(log N)`, where `N ∈ [0, ∞]` is a covering number or the inverse of the
mass of a ball. It is written as `(ENNReal.log N).toENNReal ^ (2⁻¹ : ℝ)`, which is `0` for `N ≤ 1`
and `∞` for `N = ∞`.

## Main results

* `ENNReal.monotone_sqrt_log` and `ENNReal.continuous_sqrt_log`.
* `ENNReal.sqrt_log_mul_le`: `√(log (x y)) ≤ √(log x) + √(log y)`.
* `ENNReal.sqrt_log_ofReal`: the value at a real number `x ≥ 1`.
* `ENNReal.toENNReal_log_natCast`: the logarithm of a natural number, without the square root.
-/

open scoped ENNReal

public section

namespace ENNReal

theorem monotone_sqrt_log : Monotone fun x : ℝ≥0∞ => (log x).toENNReal ^ (2⁻¹ : ℝ) :=
  fun _ _ h => rpow_le_rpow (EReal.toENNReal_le_toENNReal (log_le_log h)) (by norm_num)

theorem continuous_sqrt_log : Continuous fun x : ℝ≥0∞ => (log x).toENNReal ^ (2⁻¹ : ℝ) :=
  continuous_rpow_const.comp (EReal.continuous_toENNReal.comp continuous_log)

theorem sqrt_log_mul_le (x y : ℝ≥0∞) : (log (x * y)).toENNReal ^ (2⁻¹ : ℝ) ≤
    (log x).toENNReal ^ (2⁻¹ : ℝ) + (log y).toENNReal ^ (2⁻¹ : ℝ) := by
  rw [log_mul_add]
  exact (rpow_le_rpow EReal.toENNReal_add_le (by norm_num)).trans
    (rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

theorem sqrt_log_ofReal {x : ℝ} (hx : 1 ≤ x) :
    (log (ENNReal.ofReal x)).toENNReal ^ (2⁻¹ : ℝ) = ENNReal.ofReal √(Real.log x) := by
  rw [log_ofReal_of_pos (zero_lt_one.trans_le hx), EReal.real_coe_toENNReal,
    ofReal_rpow_of_nonneg (Real.log_nonneg hx) (by norm_num)]
  rw [← one_div, ← Real.sqrt_eq_rpow]

theorem sqrt_log_natCast {n : ℕ} (hn : 0 < n) :
    (log (n : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) = ENNReal.ofReal √(Real.log n) := by
  rw [← ENNReal.ofReal_natCast, sqrt_log_ofReal (by exact_mod_cast hn)]

/-- The logarithm of a natural number `n ≥ 1`, with values in `[0, ∞]`. -/
theorem toENNReal_log_natCast {n : ℕ} (hn : 0 < n) :
    (log (n : ℝ≥0∞)).toENNReal = ENNReal.ofReal (Real.log n) := by
  rw [← ENNReal.ofReal_natCast, log_ofReal_of_pos (Nat.cast_pos.2 hn), EReal.real_coe_toENNReal]

theorem sqrt_log_top : (log ∞).toENNReal ^ (2⁻¹ : ℝ) = ∞ := by
  simp

end ENNReal
