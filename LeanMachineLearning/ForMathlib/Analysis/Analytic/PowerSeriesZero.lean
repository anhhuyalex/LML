/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # A power series which sums to zero has zero coefficients -/

@[expose] public section

open FormalMultilinearSeries
open scoped NNReal ENNReal Topology

/-- If a power series with bounded coefficients sums to `0` at every point of the unit ball, then
all its coefficients vanish. -/
theorem eq_zero_of_hasSum_mul_pow_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : ℕ → 𝕜}
    {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C) (h : ∀ y : 𝕜, ‖y‖ < 1 → HasSum (fun n => a n * y ^ n) 0) :
    a = 0 := by
  set p := ofScalars 𝕜 a with hp
  have hrad : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound C fun n => by
    rw [NNReal.coe_one, one_pow, mul_one, hp, ofScalars_norm]
    exact ha n
  have hball : HasFPowerSeriesOnBall (fun _ : 𝕜 => (0 : 𝕜)) p 0 1 :=
    { r_le := by simpa using hrad
      r_pos := one_pos
      hasSum := fun {y} hy => by
        have hy' : ‖y‖ < 1 := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
          exact hy
        simpa only [hp, ofScalars_apply_eq, smul_eq_mul] using h y hy' }
  exact (ofScalars_series_eq_zero 𝕜).1 hball.hasFPowerSeriesAt.eq_zero

/-- Over a complete field it is enough that the sum vanishes at points accumulating at `0`, by the
principle of isolated zeros. -/
theorem eq_zero_of_frequently_hasSum_mul_pow_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {a : ℕ → 𝕜} {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C)
    (h : ∃ᶠ y in 𝓝[≠] (0 : 𝕜), HasSum (fun n => a n * y ^ n) 0) : a = 0 := by
  set p := ofScalars 𝕜 a with hp
  have hrad : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound C fun n => by
    rw [NNReal.coe_one, one_pow, mul_one, hp, ofScalars_norm]
    exact ha n
  have hfp : HasFPowerSeriesAt p.sum p 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simp) hrad)).hasFPowerSeriesAt
  refine (ofScalars_series_eq_zero 𝕜).1 (hfp.eq_zero_of_eventually
    ((AnalyticAt.frequently_zero_iff_eventually_zero ⟨p, hfp⟩).1 (h.mono fun y hy => ?_)))
  simpa only [FormalMultilinearSeries.sum, hp, ofScalars_apply_eq, smul_eq_mul] using hy.tsum_eq
