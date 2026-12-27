/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Square roots and the logarithmic mean

The two-point inequality that compares the Dirichlet form of `√f` with that of `f` and `log f`.

## Main results

* `Real.four_mul_sq_sqrt_sub_sqrt_le`: `4 (√a - √b)² ≤ (a - b) (log a - log b)` for `a, b > 0`.

## References

* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. 6 (1996).
-/

public section

namespace Real

/-- `4 (√a - √b)² ≤ (a - b) (log a - log b)` for `a, b > 0`: the logarithmic mean is at most the
square of the mean of the square roots. -/
theorem four_mul_sq_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (√a - √b) ^ 2 ≤ (a - b) * (log a - log b) := by
  wlog hab : b ≤ a generalizing a b
  · linear_combination this hb ha (le_of_not_ge hab)
  set x := √a with hx
  set y := √b with hy
  have hx0 : 0 < x := sqrt_pos.2 ha
  have hy0 : 0 < y := sqrt_pos.2 hb
  have hxy : y ≤ x := sqrt_le_sqrt hab
  have h := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div hy0).2 hxy))
  rw [add_sub_cancel, log_div hx0.ne' hy0.ne'] at h
  have e : 2 * (x / y - 1) / (x / y - 1 + 2) = 2 * (x - y) / (x + y) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (add_pos hx0 hy0)] at h
  have ha2 : a = x ^ 2 := (sq_sqrt ha.le).symm
  have hb2 : b = y ^ 2 := (sq_sqrt hb.le).symm
  rw [ha2, hb2, log_pow, log_pow]
  have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (sub_nonneg.2 hxy))
  push_cast
  linear_combination h2

end Real
