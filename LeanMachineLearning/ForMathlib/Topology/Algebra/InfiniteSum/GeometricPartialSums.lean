/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Real.Sqrt

/-!
# Geometric sums of partial sums

A geometric series does not change by more than a constant factor if its coefficients are replaced
by their partial sums: `∑ k, r ^ k (v 0 + ⋯ + v k) = (1 - r)⁻¹ ∑ k, r ^ k v k`. In chaining
arguments this gives a factor `(1 - r)⁻¹` if the number of points at the scale `k` is replaced by
the product of the numbers at the scales `0, …, k`.

## Main results

* `ENNReal.tsum_pow_mul_sum_range_succ`: the identity in `[0, ∞]`.
* `ENNReal.one_sub_mul_tsum_pow_mul_sqrt_log_prod_le`: the bound for `√(log (u 0 ⋯ u k))`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 6.25 and
  Problem 6.10(b).
-/

public section

open Finset
open scoped ENNReal

namespace ENNReal

/-- **A geometric sum of partial sums**: `∑ k, r ^ k (v 0 + ⋯ + v k) = (1 - r)⁻¹ ∑ k, r ^ k v k`.
Both sides may be infinite. -/
theorem tsum_pow_mul_sum_range_succ (r : ℝ≥0∞) (v : ℕ → ℝ≥0∞) :
    ∑' k, r ^ k * ∑ m ∈ range (k + 1), v m = (1 - r)⁻¹ * ∑' k, r ^ k * v k := by
  have h (k : ℕ) : r ^ k * ∑ m ∈ range (k + 1), v m =
      ∑' p : antidiagonal k, r ^ (p : ℕ × ℕ).2 * (r ^ (p : ℕ × ℕ).1 * v (p : ℕ × ℕ).1) := by
    rw [Finset.tsum_subtype (antidiagonal k) fun p : ℕ × ℕ => r ^ p.2 * (r ^ p.1 * v p.1),
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j => r ^ j * (r ^ i * v i), mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_range_succ_iff.1 hm)]
  simp only [h]
  rw [← tsum_sigma' fun p : Σ k : ℕ, antidiagonal k =>
    r ^ (p.2 : ℕ × ℕ).2 * (r ^ (p.2 : ℕ × ℕ).1 * v (p.2 : ℕ × ℕ).1)]
  refine (HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    fun p : ℕ × ℕ => r ^ p.2 * (r ^ p.1 * v p.1)).trans ?_
  rw [tsum_prod (f := fun i j : ℕ => r ^ j * (r ^ i * v i))]
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.tsum_mul_left]

/-- **Products in place of factors in a geometric sum.** For numbers `u k ≥ 1`,
`(1 - r) ∑ k, r ^ k √(log (u 0 ⋯ u k)) ≤ ∑ k, r ^ k √(log (u k))`. -/
theorem one_sub_mul_tsum_pow_mul_sqrt_log_prod_le (r : ℝ≥0∞) {u : ℕ → ℝ} (hu : ∀ k, 1 ≤ u k) :
    (1 - r) * ∑' k, r ^ k * ENNReal.ofReal √(Real.log (∏ m ∈ range (k + 1), u m)) ≤
      ∑' k, r ^ k * ENNReal.ofReal √(Real.log (u k)) := by
  have h (k : ℕ) : ENNReal.ofReal √(Real.log (∏ m ∈ range (k + 1), u m)) ≤
      ∑ m ∈ range (k + 1), ENNReal.ofReal √(Real.log (u m)) := by
    rw [← ofReal_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _,
      Real.log_prod fun m _ => (one_pos.trans_le (hu m)).ne']
    exact ofReal_le_ofReal
      (le_sum_of_subadditive _ Real.sqrt_zero.le Real.sqrt_add_le_add_sqrt _ _)
  calc _ ≤ (1 - r) * ((1 - r)⁻¹ * ∑' k, r ^ k * ENNReal.ofReal √(Real.log (u k))) := by
        rw [← tsum_pow_mul_sum_range_succ]
        gcongr
        exact h _
    _ ≤ 1 * ∑' k, r ^ k * ENNReal.ofReal √(Real.log (u k)) := by
        rw [← mul_assoc]
        gcongr
        exact ENNReal.mul_inv_le_one _
    _ = _ := one_mul _

end ENNReal
