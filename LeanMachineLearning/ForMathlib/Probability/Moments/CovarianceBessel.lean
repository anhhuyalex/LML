/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp

/-!
# Bessel's inequality for covariances

For pairwise uncorrelated square-integrable variables `X i`, the sum of `cov[f, X i]² / Var[X i]` is
at most `Var[f]`. This is Bessel's inequality for the centered variables, which need not be
normalized. Variables with variance zero contribute nothing.

## Main results

* `ProbabilityTheory.sum_sq_covariance_div_variance_le`.
-/

public section

open Finset MeasureTheory

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Bessel's inequality for covariances**: for pairwise uncorrelated `X i` in `L²`,
`∑ cov[f, X i]² / Var[X i] ≤ Var[f]`. -/
theorem sum_sq_covariance_div_variance_le [IsFiniteMeasure μ] {f : Ω → ℝ} {X : ι → Ω → ℝ}
    {s : Finset ι} (hf : MemLp f 2 μ) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hcov : (s : Set ι).Pairwise fun i j ↦ cov[X i, X j; μ] = 0) :
    ∑ i ∈ s, cov[f, X i; μ] ^ 2 / Var[X i; μ] ≤ Var[f; μ] := by
  classical
  set c : ι → ℝ := fun i ↦ cov[f, X i; μ] / Var[X i; μ] with hc
  have hcX (i) (hi : i ∈ s) : MemLp (c i • X i) 2 μ := (hX i hi).const_smul (c i)
  have hfZ : cov[f, ∑ i ∈ s, c i • X i; μ] = ∑ i ∈ s, cov[f, X i; μ] ^ 2 / Var[X i; μ] := by
    rw [covariance_sum_right' hcX hf]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [covariance_smul_right, hc]
    ring
  have hZ : Var[∑ i ∈ s, c i • X i; μ] = ∑ i ∈ s, cov[f, X i; μ] ^ 2 / Var[X i; μ] := by
    rw [variance_sum' hcX]
    refine sum_congr rfl fun i hi ↦ ?_
    have h0 (j) (hj : j ∈ s) (hji : j ≠ i) : cov[c i • X i, c j • X j; μ] = 0 := by
      simp [covariance_smul_left, covariance_smul_right, hcov hi hj hji.symm]
    rw [sum_eq_single_of_mem i hi h0]
    simp only [covariance_smul_left, covariance_smul_right,
      covariance_self (hX i hi).aemeasurable, hc]
    rcases eq_or_ne Var[X i; μ] 0 with h0 | h0
    · simp [h0]
    · field_simp
  have h := variance_nonneg (f - ∑ i ∈ s, c i • X i) μ
  rw [variance_sub hf (memLp_finsetSum' s hcX), hfZ, hZ] at h
  linarith

end ProbabilityTheory
