/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.ProdOneAdd
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Expansions of the finite-width corrections in the inverse width

The expansions of the width factors are cases of `Asymptotics.isBigO_finset_prod_sub_one_add`, the
first-order expansion of a finite product.

## Main results

* `NeuralNetwork.widthMomentFactor_sub_linear_isBigO`: `c = 1 + m (m - 1) / n + O(1 / n²)` for the
  width factor `c` of order `m`.
* `NeuralNetwork.widthMomentFactor_pow_sub_linear_isBigO`: the expansion of the powers of `c`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace NeuralNetwork

/-- The width factor has the first-order coefficient `m (m - 1)`. -/
theorem widthMomentFactor_sub_linear_isBigO (m : ℕ) :
    (fun n : ℕ => widthMomentFactor m n - (1 + ((m : ℝ) * (m - 1 : ℕ)) / (n : ℝ))) =O[atTop]
      (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
  have hsum : ∑ s ∈ Finset.range m, (2 * s : ℝ) = (m : ℝ) * (m - 1 : ℕ) := by
    rw [← Finset.mul_sum, mul_comm]
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two m)
    push_cast at h
    exact h
  have hu : (fun n : ℕ => ((n : ℝ)⁻¹)) =O[atTop] fun _ => (1 : ℝ) :=
    tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ
  have h := Asymptotics.isBigO_finset_prod_sub_one_add hu (Finset.range m)
    (h := fun s n => 2 * (s : ℝ) * (n : ℝ)⁻¹) (f := fun s n => 1 + 2 * s / (n : ℝ))
    (fun s _ => (Asymptotics.isBigO_refl _ _).const_mul_left _) fun s _ =>
      (Asymptotics.isBigO_zero (E' := ℝ) _ _).congr_left fun n => by
        rw [div_eq_mul_inv, sub_self]
  simpa [widthMomentFactor_def, ← Finset.sum_mul, hsum, div_eq_mul_inv] using h

/-- The powers of the width factor, for a fixed number `h` of hidden layers of equal width, have the
first-order coefficient `h m (m - 1)`. -/
theorem widthMomentFactor_pow_sub_linear_isBigO (m h : ℕ) :
    (fun n : ℕ => widthMomentFactor m n ^ h -
      (1 + ((h : ℝ) * (m : ℝ) * (m - 1 : ℕ)) / (n : ℝ))) =O[atTop]
      (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
  have hu : (fun n : ℕ => ((n : ℝ)⁻¹)) =O[atTop] fun _ => (1 : ℝ) :=
    tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ
  have h := Asymptotics.isBigO_finset_prod_sub_one_add hu (Finset.range h)
    (h := fun _ n => (m : ℝ) * (m - 1 : ℕ) * (n : ℝ)⁻¹) (f := fun _ n => widthMomentFactor m n)
    (fun _ _ => (Asymptotics.isBigO_refl _ _).const_mul_left _) fun _ _ => by
      simpa [div_eq_mul_inv] using widthMomentFactor_sub_linear_isBigO m
  simpa [div_eq_mul_inv, mul_assoc] using h

/-- Quadratic remainder for `exp (2 r) - 1` at zero. This is the expansion of the fourth cumulant in
the joint limit of depth and width. -/
theorem exp_two_sub_linear_isBigO :
    (fun r : ℝ => Real.exp (2 * r) - 1 - 2 * r) =O[nhds 0]
      (fun r : ℝ => r ^ 2) := by
  have h := (Real.exp_sub_sum_range_isBigO_pow 2).comp_tendsto
    (show Tendsto (fun r : ℝ => 2 * r) (nhds 0) (nhds 0) by
      simpa using (continuous_const_mul (2 : ℝ)).tendsto 0)
  refine (h.congr_left fun r => ?_).trans ?_
  · simp [Finset.sum_range_succ]
    ring
  · simpa [Function.comp_def, mul_pow] using
      Asymptotics.isBigO_const_mul_self ((2 : ℝ) ^ 2) (fun r : ℝ => r ^ 2) (nhds 0)

/-- Cubic remainder for the coefficient `exp (6 r) - 3 exp (2 r) + 2` of the third cumulant of the
random variance in the joint limit of depth and width. -/
theorem exp_six_sub_three_exp_two_add_two_isBigO :
    (fun r : ℝ => Real.exp (6 * r) - 3 * Real.exp (2 * r) + 2 - 12 * r ^ 2) =O[nhds 0]
      (fun r : ℝ => r ^ 3) := by
  have h (c : ℝ) : (fun r : ℝ => Real.exp (c * r) - (1 + c * r + (c * r) ^ 2 / 2))
      =O[nhds 0] fun r : ℝ => r ^ 3 := by
    have h := (Real.exp_sub_sum_range_isBigO_pow 3).comp_tendsto
      (show Tendsto (fun r : ℝ => c * r) (nhds 0) (nhds 0) by
        simpa using (continuous_const_mul c).tendsto 0)
    refine (h.congr_left fun r => ?_).trans ?_
    · simp [Finset.sum_range_succ]
    · simpa [Function.comp_def, mul_pow] using
        Asymptotics.isBigO_const_mul_self (c ^ 3) (fun r : ℝ => r ^ 3) (nhds 0)
  exact ((h 6).sub ((h 2).const_mul_left 3)).congr_left fun r => by ring

end NeuralNetwork

end

end
