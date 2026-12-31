/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance

/-!
# Variances of a family, of its sum and of its differences

For a finite family of square integrable functions, the sum of the variances is determined by the
variance of the sum and by the variances of the differences.

## Main results

* `ProbabilityTheory.card_mul_sum_variance_eq`: the number of functions times the sum of their
  variances is the variance of the sum plus half the sum of the variances of all differences.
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

end ProbabilityTheory
