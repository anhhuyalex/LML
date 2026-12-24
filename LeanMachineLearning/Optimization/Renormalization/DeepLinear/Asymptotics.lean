/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
public import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.ProdOneAdd
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reusable asymptotics for finite-width corrections

The first theorem is independent of probability and neural networks.  It is the case `u n = 1 / n`
of `Asymptotics.isBigO_finset_prod_sub_one_add`, from which the fixed-depth expansions follow.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace Asymptotics

universe u

/-- First-order expansion of a finite product of `1 + aᵢ/n`.

Informal proof: induct on `s`.  Multiplying the induction hypothesis by `1+a/n` adds `a/n` to the
linear term.  The cross term is a constant multiple of `n⁻²`, while the old remainder remains
`O(n⁻²)` because `1+a/n` is eventually bounded.  This is the elementary finite-product expansion;
see <https://en.wikipedia.org/wiki/Big_O_notation#Properties> for the closure rules.
-/
theorem finset_prod_one_add_inv_sub {ι : Type u} (s : Finset ι) (a : ι → ℝ) :
    (fun n : ℕ =>
      (∏ i ∈ s, (1 + a i / (n : ℝ))) -
        (1 + (∑ i ∈ s, a i) / (n : ℝ))) =O[atTop]
      (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
  have hu : (fun n : ℕ => ((n : ℝ)⁻¹)) =O[atTop] fun _ => (1 : ℝ) :=
    tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ
  have h := isBigO_finset_prod_sub_one_add hu s a
    (f := fun i n => 1 + a i / (n : ℝ)) fun i _ =>
      (isBigO_zero (E' := ℝ) _ _).congr_left fun n => by rw [div_eq_mul_inv, sub_self]
  simpa [div_eq_mul_inv] using h

end Asymptotics

namespace NeuralNetwork.DeepLinear

/-- The width factor has linear coefficient `m(m-1)`.

Informal proof: apply `Asymptotics.finset_prod_one_add_inv_sub` to `a_s=2s` on `range m` and use
`2 * ∑ s<m s = m(m-1)`.  Source: `docs/Renormalization.md`, expansion following equation
`eq:combinatorial-2m`.
-/
theorem widthMomentFactor_sub_linear_isBigO (m : ℕ) :
    (fun n : ℕ => widthMomentFactor m n -
      (1 + ((m : ℝ) * (m - 1 : ℕ)) / (n : ℝ))) =O[atTop]
      (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
  have hsum : ∑ s ∈ Finset.range m, (2 * s : ℝ) = (m : ℝ) * (m - 1 : ℕ) := by
    rw [← Finset.mul_sum, mul_comm]
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two m)
    push_cast at h
    exact h
  simpa only [widthMomentFactor_def, hsum] using
    Asymptotics.finset_prod_one_add_inv_sub (Finset.range m) fun s : ℕ => (2 * s : ℝ)

/-- Fixed-depth expansion of the equal-width correction.

Informal proof: raise the preceding expansion to the fixed natural power `depth`; the finite
binomial expansion has linear term `depth * m(m-1)/n` and every remaining nonconstant term is
`O(n⁻²)`.  Source: `docs/Renormalization.md`, equation `eq:deep-linear-2m-leading`.
-/
theorem equalWidthCorrection_sub_linear_isBigO (m depth : ℕ) :
    (fun n : ℕ => widthMomentFactor m n ^ depth -
      (1 + ((depth : ℝ) * (m : ℝ) * (m - 1 : ℕ)) / (n : ℝ))) =O[atTop]
      (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
  have hu : (fun n : ℕ => ((n : ℝ)⁻¹)) =O[atTop] fun _ => (1 : ℝ) :=
    tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ
  have h := Asymptotics.isBigO_finset_prod_sub_one_add hu (Finset.range depth)
    (fun _ => (m : ℝ) * (m - 1 : ℕ)) (f := fun _ n => widthMomentFactor m n) fun _ _ => by
      simpa [div_eq_mul_inv] using widthMomentFactor_sub_linear_isBigO m
  simpa [div_eq_mul_inv, mul_assoc] using h

/-- Quadratic remainder for `exp (2r) - 1` at zero.

Informal proof: specialize `Real.exp_sub_sum_range_isBigO_pow` at order two and rescale the
argument by two; the first two Taylor terms are `1+2r`.  Source:
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/ExpDeriv.html>.
-/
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

/-- Cubic remainder for the connected sixth-order double-scaling coefficient.

Informal proof: expand `exp (6r)` and `exp (2r)` to second order with
`Real.exp_sub_sum_range_isBigO_pow`; constant and linear terms cancel and the quadratic term is
`12r²`.  Closure of `IsBigO` under finite linear combinations absorbs the cubic remainders.
Source:
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/ExpDeriv.html>.
-/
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

end NeuralNetwork.DeepLinear

end

end
