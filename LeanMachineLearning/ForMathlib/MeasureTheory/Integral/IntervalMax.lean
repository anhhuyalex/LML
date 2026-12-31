/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral of the maximum of a constant and the variable

## Main results

* `intervalIntegral.integral_max_const_left`: the integral of `max a t` over an interval that
  contains `a`.
* `intervalIntegral.integral_max_add_max_div_two_sub_max`: the difference in Jensen's inequality for
  two values with equal weights.
-/

public section

open Set

namespace intervalIntegral

/-- For `a ∈ [u, v]` the integral of `max a t` over `[u, v]` is `a (a - u) + (v² - a²) / 2`. -/
theorem integral_max_const_left {a u v : ℝ} (ha : a ∈ Icc u v) :
    ∫ t in u..v, max a t = a * (a - u) + (v ^ 2 - a ^ 2) / 2 := by
  have h1 : EqOn (fun t => max a t) (fun _ => a) (uIcc u a) := fun t ht =>
    max_eq_left (uIcc_of_le ha.1 ▸ ht).2
  have h2 : EqOn (fun t => max a t) (fun t => t) (uIcc a v) := fun t ht =>
    max_eq_right (uIcc_of_le ha.2 ▸ ht).1
  have hc : Continuous fun t => max a t := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable u a) (hc.intervalIntegrable a v),
    integral_congr h1, integral_congr h2]
  simp only [integral_const, integral_id, smul_eq_mul]
  ring

/-- For `x, y ∈ [u, v]` with the midpoint `c`, the integral of `(max x t + max y t) / 2 - max c t`
over `[u, v]` is `(y - x)² / 8`. This is the difference in Jensen's inequality for `a ↦ max a t`. -/
theorem integral_max_add_max_div_two_sub_max {x y u v : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    ∫ t in u..v, ((max x t + max y t) / 2 - max ((x + y) / 2) t) = (y - x) ^ 2 / 8 := by
  have hc : (x + y) / 2 ∈ Icc u v :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hi (a : ℝ) : IntervalIntegrable (fun t => max a t) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun t => max a t).intervalIntegrable _ _
  rw [integral_sub (((hi x).add (hi y)).div_const 2) (hi _), integral_div,
    integral_add (hi x) (hi y)]
  rw [integral_max_const_left hx, integral_max_const_left hy, integral_max_const_left hc]
  ring

end intervalIntegral
