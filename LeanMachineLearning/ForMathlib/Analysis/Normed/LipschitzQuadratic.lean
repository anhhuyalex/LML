/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz constants from a quadratic upper bound

If `f y - f x ≤ K ‖y - x‖ + C ‖y - x‖²` for all `x`, `y` in a real normed space, then `f` is
`K`-Lipschitz: the quadratic term is removed by cutting the segment `[x, y]` into small pieces.
The constant `C` is arbitrary.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function with `f y - f x ≤ K ‖y - x‖ + C ‖y - x‖²` for all `x`, `y` is `K`-Lipschitz. -/
theorem LipschitzWith.of_sub_le_mul_norm_add_mul_sq {f : E → ℝ} {K : ℝ≥0} {C : ℝ}
    (h : ∀ x y, f y - f x ≤ K * ‖y - x‖ + C * ‖y - x‖ ^ 2) : LipschitzWith K f := by
  refine LipschitzWith.of_le_add_mul K fun y x => ?_
  rw [dist_eq_norm, ← sub_le_iff_le_add']
  have hn : ∀ n : ℕ, n ≠ 0 → f y - f x ≤ K * ‖y - x‖ + C * ‖y - x‖ ^ 2 * (n : ℝ)⁻¹ := by
    intro n hn
    set z : ℕ → E := fun k => x + ((k : ℝ) / n) • (y - x) with hz
    have hstep : ∀ k, z (k + 1) - z k = (n : ℝ)⁻¹ • (y - x) := fun k => by
      simp only [hz, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    have hsum : ∑ k ∈ Finset.range n, (f (z (k + 1)) - f (z k)) = f y - f x := by
      rw [Finset.sum_range_sub fun k => f (z k)]
      simp [hz, hn]
    rw [← hsum]
    refine (Finset.sum_le_sum fun k _ => h (z k) (z (k + 1))).trans_eq ?_
    simp only [hstep, norm_smul, norm_inv, Real.norm_natCast, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
  refine ge_of_tendsto (x := atTop) (f := fun n : ℕ => (K : ℝ) * ‖y - x‖ +
    C * ‖y - x‖ ^ 2 * (n : ℝ)⁻¹) ?_ ((eventually_ne_atTop 0).mono hn)
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using (h0.const_mul (C * ‖y - x‖ ^ 2)).const_add ((K : ℝ) * ‖y - x‖)
