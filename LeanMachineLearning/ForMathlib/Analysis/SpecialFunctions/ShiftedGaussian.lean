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
`integral_gaussian` and `integrable_exp_neg_mul_sq`.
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
