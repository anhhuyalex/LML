/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Shifted Gaussian integrals

`∫ exp (-b (z - a)²) dz = √(π / b)` and its integrability for `b > 0`; the unshifted statements are
`integral_gaussian` and `integrable_exp_neg_mul_sq`. If `w x ≤ A - b (x - a)²`, then the product of
`exp (w x)` with every power of `x - a` is integrable.
-/

@[expose] public section

open MeasureTheory

/-- The integral of a shifted Gaussian: `∫ exp (-b (z - a)²) = √(π / b)`. -/
theorem integral_exp_neg_mul_sq_sub {b : ℝ} (a : ℝ) :
    ∫ z : ℝ, Real.exp (-b * (z - a) ^ 2) = √(Real.pi / b) := by
  rw [integral_sub_right_eq_self (fun z => Real.exp (-b * z ^ 2)) a]
  exact integral_gaussian b

/-- A shifted Gaussian is integrable for `b > 0`. -/
theorem integrable_exp_neg_mul_sq_sub {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun z : ℝ => Real.exp (-b * (z - a) ^ 2)) :=
  (integrable_exp_neg_mul_sq hb).comp_sub_right a

/-- **Moments of a density with Gaussian decay.** If `w x ≤ A - b (x - a)²` with `b > 0`, then
`(x - a)ⁿ exp (w x)` is integrable for every `n`. -/
theorem integrable_sub_pow_mul_exp_of_le_sub_mul_sq {w : ℝ → ℝ} (hw : AEMeasurable w) {A a b : ℝ}
    (hb : 0 < b) (h : ∀ x, w x ≤ A - b * (x - a) ^ 2) (n : ℕ) :
    Integrable fun x => (x - a) ^ n * Real.exp (w x) := by
  have hi : Integrable fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq hb (s := n) (by linarith [n.cast_nonneg (α := ℝ)])
  refine Integrable.mono' ((hi.comp_sub_right a).norm.const_mul (Real.exp A))
    (((measurable_id.sub_const a).pow_const n).aemeasurable.mul hw.exp).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
  gcongr
  linarith [h x]
