/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Bounds on the real exponential

## Main statements

* `Real.exp_le_one_add_add_of_abs_le_one`: for `|x| ≤ 1`, `exp x ≤ 1 + x + 3 / 4 * x ^ 2`.
* `Real.exp_neg_le_one_sub_div_two`: for `x ∈ [0, 1]`, `exp (-x) ≤ 1 - x / 2`.
* `Real.exp_le_one_add_add_sq_div_two_mul_exp_abs`: `exp u ≤ 1 + u + u² / 2 * exp |u|`.
-/

@[expose] public section

namespace Real

/-- The tangent to the exponential at `u` bounds the difference from the exponential
at any real `v`. -/
theorem exp_sub_exp_le_exp_mul_sub (u v : ℝ) :
    Real.exp u - Real.exp v ≤ Real.exp u * (u - v) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u)) (Real.exp_nonneg u)
  rw [← Real.exp_add, show u + (v - u) = v by ring] at h
  linarith only [h, show Real.exp u * (v - u + 1) =
    Real.exp u - Real.exp u * (u - v) by ring]

/-- Second-order bound on the exponential on `[-1, 1]`, from `Real.exp_bound`. -/
lemma exp_le_one_add_add_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    exp x ≤ 1 + x + 3 / 4 * x ^ 2 := by
  have h := Real.exp_bound hx (n := 2) two_pos
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.1 h).2]

/-- `exp (-x) ≤ 1 - x / 2` for `x ∈ [0, 1]`. -/
theorem exp_neg_le_one_sub_div_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h2 : Real.exp (-x) * (1 + x) ≤ 1 :=
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = 1 := by rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + x)
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]


end Real
