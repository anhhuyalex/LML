/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv

/-!
# Poisson bounds in terms of square roots

The rate function `h u = (1 + u) log (1 + u) - u` of the Poisson law satisfies
`2 (√(1 + u) - 1)² ≤ h u` for `u ≥ 0`. The two sides agree to the second order at `0`.

So a number `z` with `θ z ≤ L + m (exp θ - 1)` for all `θ > 0` satisfies `√z ≤ √m + √(L / 2)`. This
is the situation of the mean `z` of a maximum of variables whose exponential moments are at most the
ones of a Poisson variable with the mean `m`, where `L` is the logarithm of their number.

## Main results

* `Real.two_mul_sqrt_sub_one_sq_le_bennettH`: the bound for the rate function.
* `Real.sqrt_le_sqrt_add_sqrt_of_forall_mul_le`: the bound for `√z`.
-/

public section

namespace Real

/-- The rate function of the Poisson law above its mean: `2 (√(1 + u) - 1)² ≤ h u`. -/
theorem two_mul_sqrt_sub_one_sq_le_bennettH {u : ℝ} (hu : 0 ≤ u) :
    2 * (√(1 + u) - 1) ^ 2 ≤ u.bennettH := by
  obtain ⟨w, hw, hwu⟩ : ∃ w, 1 ≤ w ∧ 1 + u = w ^ 2 :=
    ⟨√(1 + u), one_le_sqrt.2 (by linarith), (sq_sqrt (by linarith)).symm⟩
  have hw0 : 0 < w := by linarith
  have hlog := two_mul_sub_one_div_add_one_le_log hw
  rw [div_le_iff₀ (by linarith)] at hlog
  rw [bennettH_def, hwu, sqrt_sq hw0.le]
  rw [log_pow, Nat.cast_ofNat]
  have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * w ^ 2)
  have h2 : 0 ≤ (w - 1) ^ 3 := pow_nonneg (by linarith) 3
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < w + 1)
  have h3 : u = w ^ 2 - 1 := by linarith
  rw [h3]
  linarith

/-- If `θ z ≤ L + m (exp θ - 1)` for all `θ > 0`, then `√z ≤ √m + √(L / 2)`. -/
theorem sqrt_le_sqrt_add_sqrt_of_forall_mul_le {z m L : ℝ} (hm : 0 ≤ m)
    (h : ∀ θ > 0, θ * z ≤ L + m * (exp θ - 1)) : √z ≤ √m + √(L / 2) := by
  rcases le_or_gt z m with hzm | hzm
  · exact (sqrt_le_sqrt hzm).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rcases hm.eq_or_lt with rfl | hm
  · -- without the second summand, `z ≤ L / θ` for every `θ`
    have h1 := h (L / z + 1)
    simp only [zero_mul, add_zero] at h h1
    rcases le_or_gt L 0 with hL | hL
    · linarith [h 1 one_pos]
    · have h2 := h1 (by positivity)
      rw [add_mul, div_mul_cancel₀ _ hzm.ne'] at h2
      linarith
  have hz := hm.trans hzm
  have h1 := h (log (z / m)) (log_pos ((one_lt_div hm).2 hzm))
  rw [exp_log (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left (two_mul_sqrt_sub_one_sq_le_bennettH
    (sub_nonneg.2 ((one_le_div hm).2 hzm.le))) hm.le
  have h3 : √m * √(z / m) = √z := by rw [← sqrt_mul hm.le, mul_div_cancel₀ _ hm.ne']
  rw [bennettH_def, add_sub_cancel] at h2
  have h4 : 2 * (√z - √m) ^ 2 ≤ L := by
    have h5 : 2 * (√z - √m) ^ 2 = √m ^ 2 * (2 * (√(z / m) - 1) ^ 2) := by
      rw [← h3]
      ring
    rw [sq_sqrt hm.le] at h5
    have h6 : m * (z / m * log (z / m) - (z / m - 1)) = log (z / m) * z - m * (z / m - 1) := by
      field_simp
    rw [h5]
    linarith
  have h7 : √z - √m ≤ √(L / 2) := le_sqrt_of_sq_le (by linarith)
  linarith

end Real
