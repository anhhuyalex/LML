/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The map `c ↦ (c + t) / (1 + c t)`

On `-1 ≤ c ≤ 1` this is `tanh (artanh c + artanh t)`: the correlation of two Ising spins after one
more edge of coupling `artanh t` is added between them. It maps `[-1, 1]` into itself and is
Lipschitz there with constant `(1 + t) / (1 - t)`.
-/

@[expose] public section

namespace Real

/-- `(c + t) / (1 + c t)` stays in `[-1, 1]` when `c` does and `|t| < 1`. -/
theorem abs_add_div_one_add_mul_le_one {c t : ℝ} (hc : |c| ≤ 1) (ht : |t| < 1) :
    |(c + t) / (1 + c * t)| ≤ 1 := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have hct : |c * t| < 1 := by
    rw [abs_mul]
    calc |c| * |t| ≤ 1 * |t| := by gcongr
      _ < 1 := by simpa using ht
  have hd : 0 < 1 + c * t := by linarith [(abs_lt.1 hct).1]
  rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  constructor <;> nlinarith

/-- **`c ↦ (c + t) / (1 + c t)` is Lipschitz on `[-1, ∞)`** for `0 ≤ t < 1`, with constant
`(1 + t) / (1 - t)`: its derivative is `(1 - t²) / (1 + c t)²`. -/
theorem abs_add_div_one_add_mul_sub_le {c c' t : ℝ} (hc : -1 ≤ c) (hc' : -1 ≤ c') (ht0 : 0 ≤ t)
    (ht : t < 1) :
    |(c + t) / (1 + c * t) - (c' + t) / (1 + c' * t)| ≤ (1 + t) / (1 - t) * |c - c'| := by
  have h1t : 0 < 1 - t := sub_pos.2 ht
  have hd : 1 - t ≤ 1 + c * t := by nlinarith
  have hd' : 1 - t ≤ 1 + c' * t := by nlinarith
  have hp : 0 < 1 + c * t := h1t.trans_le hd
  have hp' : 0 < 1 + c' * t := h1t.trans_le hd'
  rw [div_sub_div _ _ hp.ne' hp'.ne', abs_div, abs_of_pos (mul_pos hp hp'),
    div_le_iff₀ (mul_pos hp hp')]
  have : (c + t) * (1 + c' * t) - (1 + c * t) * (c' + t) = (1 - t ^ 2) * (c - c') := by ring
  rw [this, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2)]
  have h2 : (1 - t) * (1 - t) ≤ (1 + c * t) * (1 + c' * t) := mul_le_mul hd hd' h1t.le hp.le
  calc (1 - t ^ 2) * |c - c'| = (1 + t) / (1 - t) * ((1 - t) * (1 - t)) * |c - c'| := by
        field_simp; ring
    _ ≤ (1 + t) / (1 - t) * ((1 + c * t) * (1 + c' * t)) * |c - c'| := by
        gcongr
    _ = _ := by ring

end Real
