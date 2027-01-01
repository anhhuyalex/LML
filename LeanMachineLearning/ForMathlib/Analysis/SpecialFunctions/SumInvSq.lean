/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Weights for finite sequences of natural numbers

In chaining arguments the pieces of a sequence of numbered partitions are given by finite sequences
of natural numbers. The products of the numbers `c / (k + 1) ^ 2` along a sequence are summable
weights if `c` is small.

## Main results

* `hasSum_inv_add_one_sq`: `∑ k, 1 / (k + 1) ^ 2 = π ^ 2 / 6`.
* `summable_and_tsum_inv_add_one_sq_le_two`: `∑ k, 1 / (k + 1) ^ 2 ≤ 2`.
* `ENNReal.tsum_sigma_prod_fin_succ`: the sum over all finite nonempty sequences of the products
  of a weight is `S / (1 - S)`, where `S` is the sum of the weight.
-/

open scoped ENNReal

public section

/-- The Basel series, indexed from `0`: `∑ k, 1 / (k + 1) ^ 2 = π ^ 2 / 6`. -/
theorem hasSum_inv_add_one_sq :
    HasSum (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two

/-- The weights `1 / (k + 1) ^ 2` have sum at most `2`. -/
theorem summable_and_tsum_inv_add_one_sq_le_two : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) ∧
    ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  refine ⟨hasSum_inv_add_one_sq.summable, hasSum_inv_add_one_sq.tsum_eq.trans_le ?_⟩
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- The sum over all finite nonempty sequences of the products of a weight is a geometric series in
the sum of the weight. -/
theorem ENNReal.tsum_sigma_prod_fin_succ {κ : Type*} (f : κ → ℝ≥0∞) :
    ∑' x : Σ n : ℕ, Fin (n + 1) → κ, ∏ m, f (x.2 m) = (∑' k, f k) * (1 - ∑' k, f k)⁻¹ := by
  rw [tsum_sigma' fun x : Σ n : ℕ, Fin (n + 1) → κ => ∏ m, f (x.2 m)]
  have h (n : ℕ) : ∑' q : Fin (n + 1) → κ, ∏ m, f (q m) = (∑' k, f k) ^ (n + 1) := by
    rw [← ENNReal.prod_tsum fun _ : Fin (n + 1) => f]
    simp
  simp only [h, ENNReal.tsum_geometric_add_one]
