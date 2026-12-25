/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Perturbed contractions

A nonnegative sequence which contracts up to a vanishing error tends to zero.

## Main results

* `Real.tendsto_zero_of_le_mul_add`

## References

The statement is elementary and is taken from none of the source texts of this library.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- If `u ≥ 0` satisfies `u (n + 1) ≤ q * u n + e n` eventually, with `q < 1` and `e → 0`, then
`u → 0`. -/
theorem tendsto_zero_of_le_mul_add {u e : ℕ → ℝ} {q : ℝ} (hu : ∀ n, 0 ≤ u n) (hq0 : 0 ≤ q)
    (hq : q < 1) (h : ∀ᶠ n in atTop, u (n + 1) ≤ q * u n + e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hq1 : 0 < 1 - q := sub_pos.2 hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (he.eventually_le_const
    (show 0 < (1 - q) * (ε / 2) by positivity)))
  have hbound (k : ℕ) : u (N + k) ≤ q ^ k * u N + ε / 2 := by
    induction k with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hN (N + k) (Nat.le_add_right N k)
      calc u (N + (k + 1)) ≤ q * u (N + k) + e (N + k) := h1
        _ ≤ q * (q ^ k * u N + ε / 2) + (1 - q) * (ε / 2) := by gcongr
        _ = q ^ (k + 1) * u N + ε / 2 := by ring
  have hlim : Tendsto (fun k => q ^ k * u N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (u N)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually_lt_const (half_pos hε))
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]
  linarith [hbound k, hK k (Nat.le_of_add_le_add_left hn)]

end Real
