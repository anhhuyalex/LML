/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Removing the constant from a geometric bound

If a real sequence satisfies `a m ^ 2 ≤ c * a (2 * m)` and `a m ≤ K * r ^ m` for some constant `K`,
then `a 1 ≤ r * c`. For the moments `a m = ⟪T ^ m x, x⟫` of a symmetric operator the first
inequality is the Cauchy–Schwarz inequality with `c = ‖x‖ ^ 2`, so a geometric bound for large `m`
with a bad constant gives a bound for one step with the constant one.

## Main results

* `Real.le_mul_of_sq_le_mul_two_mul`
-/

public section

open Filter
open scoped Topology

/-- **Removing the constant from a geometric bound.** If `a m ^ 2 ≤ c * a (2 * m)` and
`a m ≤ K * r ^ m` for all `m`, then `a 1 ≤ r * c`: the constant `K` disappears. -/
theorem Real.le_mul_of_sq_le_mul_two_mul {a : ℕ → ℝ} {c K r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hsq : ∀ m, a m ^ 2 ≤ c * a (2 * m)) (hK : ∀ m, a m ≤ K * r ^ m) : a 1 ≤ r * c := by
  rcases hc.eq_or_lt with rfl | hc
  · have h1 : a 1 ^ 2 ≤ 0 := by simpa using hsq 1
    simpa using (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _)) |>.le
  by_contra! hlt
  set q := a 1 / c with hq
  have hrq : r < q := (lt_div_iff₀ hc).2 hlt
  have hq0 : 0 < q := hr.trans_lt hrq
  have hiter (n : ℕ) : q ^ 2 ^ n ≤ a (2 ^ n) / c := by
    induction n with
    | zero => simp [hq]
    | succ n ih =>
      rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) hc, mul_comm (2 ^ n) 2]
      calc a (2 ^ n) ^ 2 * c ≤ c * a (2 * 2 ^ n) * c := by gcongr; exact hsq _
        _ = a (2 * 2 ^ n) * c ^ 2 := by ring
  have hlim : Tendsto (fun n : ℕ => K / c * (r / q) ^ 2 ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hq0.le)
      ((div_lt_one hq0).2 hrq)).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using h.const_mul (K / c)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have hpow : 0 < q ^ 2 ^ n := pow_pos hq0 _
  refine (((hiter n).trans (div_le_div_of_nonneg_right (hK _) hc.le))).not_gt ?_
  rw [div_pow, ← mul_div_assoc, div_lt_one hpow] at hn
  rwa [mul_div_right_comm]
