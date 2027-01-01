/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The square root of an affine function

In interpolation arguments the variance of a Gaussian variable is an affine function of the time,
and its standard deviation is the square root. This file has the derivative of the standard
deviation near a time at which the variance is positive.

## Main results

* `Real.hasDerivAt_sqrt_add_mul`: the derivative of `s ↦ √(u + s * v)`.
* `Real.hasDerivAt_sqrt_segment`: the derivative inside the segment between two nonnegative values.

## References

No particular source: this is the chain rule.
-/

public section

open Filter
open scoped Topology

/-- **The square root of an affine function.** If `u + t * v > 0`, then `s ↦ √(u + s * v)` is
continuously differentiable near `t`. The product of the function and its derivative is `v / 2`. -/
theorem Real.hasDerivAt_sqrt_add_mul {u v t : ℝ} (h : 0 < u + t * v) :
    (∀ᶠ s in 𝓝 t, HasDerivAt (fun s => √(u + s * v)) (v / (2 * √(u + s * v))) s) ∧
    (∀ᶠ s in 𝓝 t, ContinuousAt (fun s => v / (2 * √(u + s * v))) s) ∧
    v / (2 * √(u + t * v)) * √(u + t * v) = v / 2 := by
  have hc : Continuous fun s : ℝ => u + s * v := by fun_prop
  have hp : ∀ᶠ s in 𝓝 t, 0 < u + s * v := hc.continuousAt.eventually_const_lt h
  refine ⟨hp.mono fun s hs => ?_, hp.mono fun s hs => ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => u + s * v) v s := by
      simpa using ((hasDerivAt_id s).mul_const v).const_add u
    exact h1.sqrt hs.ne'
  · exact continuousAt_const.div (by fun_prop) (mul_pos two_pos (sqrt_pos.2 hs)).ne'
  · have h0 := (sqrt_pos.2 h).ne'
    generalize √(u + t * v) = r at h0
    field_simp

/-- **The square root along a segment.** For `x, y ≥ 0`, also if both are `0`, the function
`s ↦ √(x + s * (y - x))` is continuously differentiable at every `t` with `0 < t < 1`. The product
of the function and its derivative is `(y - x) / 2`. -/
theorem Real.hasDerivAt_sqrt_segment {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ᶠ s in 𝓝 t, HasDerivAt (fun s => √(x + s * (y - x)))
      ((y - x) / (2 * √(x + s * (y - x)))) s) ∧
    (∀ᶠ s in 𝓝 t, ContinuousAt (fun s => (y - x) / (2 * √(x + s * (y - x)))) s) ∧
    (y - x) / (2 * √(x + t * (y - x))) * √(x + t * (y - x)) = (y - x) / 2 := by
  rcases (add_nonneg hx hy).eq_or_lt' with h | h
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg_left hx hy).1 h
    simp [hasDerivAt_const, continuousAt_const]
  refine hasDerivAt_sqrt_add_mul ?_
  rcases hx.eq_or_lt' with rfl | hx'
  · simpa using mul_pos ht.1 (by simpa using h)
  · nlinarith [mul_nonneg ht.1.le hy, mul_pos (sub_pos.2 ht.2) hx']
