/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Variances of a family, of its sum and of its differences

For a finite family of square integrable functions, the sum of the variances is determined by the
variance of the sum and by the variances of the differences.

## Main results

* `ProbabilityTheory.card_mul_sum_variance_eq`: the number of functions times the sum of their
  variances is the variance of the sum plus half the sum of the variances of all differences.
* `ProbabilityTheory.sum_variance_le_of_blocks`: a bound for the sum of the variances by the
  variances of the sums over blocks and of the differences inside the blocks.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ}
  {s : Finset ι}

/-- **Variances of a family, of its sum and of its differences:**
`|s| ∑ j ∈ s, Var X j = Var (∑ j ∈ s, X j) + (∑ j ∈ s, ∑ k ∈ s, Var (X j - X k)) / 2`. -/
theorem card_mul_sum_variance_eq (hX : ∀ j ∈ s, MemLp (X j) 2 μ) :
    (s.card : ℝ) * ∑ j ∈ s, Var[X j; μ] = Var[fun ω => ∑ j ∈ s, X j ω; μ] +
      (∑ j ∈ s, ∑ k ∈ s, Var[fun ω => X j ω - X k ω; μ]) / 2 := by
  have h1 : Var[fun ω => ∑ j ∈ s, X j ω; μ] = ∑ j ∈ s, ∑ k ∈ s, cov[X j, X k; μ] := by
    rw [variance_fun_sum' hX]
  have h2 : ∑ j ∈ s, ∑ k ∈ s, Var[fun ω => X j ω - X k ω; μ] =
      ∑ j ∈ s, ∑ k ∈ s, (Var[X j; μ] - 2 * cov[X j, X k; μ] + Var[X k; μ]) :=
    Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk =>
      variance_fun_sub (hX j hj) (hX k hk)
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- **Variances from block sums.** Let the blocks `t k`, `k ∈ K`, have `q ≠ 0` elements each. If
the variance of the sum over the block `t k` is at most `c k`, then the sum of all variances is at
most `q⁻¹ * ∑ k ∈ K, c k` plus `(2 * q)⁻¹` times the sum of the variances of all differences of two
functions in the same block. -/
theorem sum_variance_le_of_blocks {J : Type*} {K : Finset J} {t : J → Finset ι}
    (hX : ∀ k ∈ K, ∀ j ∈ t k, MemLp (X j) 2 μ) {q : ℕ} (hq : q ≠ 0)
    (hcard : ∀ k ∈ K, (t k).card = q)
    {c : J → ℝ} (hc : ∀ k ∈ K, Var[fun ω => ∑ j ∈ t k, X j ω; μ] ≤ c k) :
    ∑ k ∈ K, ∑ j ∈ t k, Var[X j; μ] ≤ (q : ℝ)⁻¹ * ∑ k ∈ K, c k +
      (2 * q : ℝ)⁻¹ * ∑ k ∈ K, ∑ i ∈ t k, ∑ j ∈ t k, Var[fun ω => X i ω - X j ω; μ] := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.bot_lt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have h := card_mul_sum_variance_eq (hX k hk)
  rw [hcard k hk] at h
  have h2 := hc k hk
  rw [← mul_le_mul_iff_right₀ hq', h]
  field_simp
  linarith

end ProbabilityTheory
