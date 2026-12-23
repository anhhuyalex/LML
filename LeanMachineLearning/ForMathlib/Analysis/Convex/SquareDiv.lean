/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The quotient of a square by a positive number is convex

The function `(x, v) ↦ x ^ 2 / v` is convex on `𝕜 × (0, ∞)`.

## Main results

* `convexOn_sq_div`
-/

public section

open Set

/-- The function `(x, v) ↦ x ^ 2 / v` is convex for `v > 0`. -/
theorem convexOn_sq_div {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    ConvexOn 𝕜 (univ ×ˢ Ioi 0) fun p : 𝕜 × 𝕜 => p.1 ^ 2 / p.2 := by
  refine ⟨convex_univ.prod (convex_Ioi 0), ?_⟩
  rintro ⟨x, v⟩ ⟨-, hv⟩ ⟨y, w⟩ ⟨-, hw⟩ a b ha hb hab
  simp only [mem_Ioi] at hv hw
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have h : 0 < a * v + b * w := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hw
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hv) (mul_nonneg hb hw.le)
  rw [div_le_iff₀ h, ← sub_nonneg]
  have e : (a * (x ^ 2 / v) + b * (y ^ 2 / w)) * (a * v + b * w) - (a * x + b * y) ^ 2 =
      a * b * (x * w - y * v) ^ 2 / (v * w) := by
    field_simp
    ring
  rw [e]
  positivity
