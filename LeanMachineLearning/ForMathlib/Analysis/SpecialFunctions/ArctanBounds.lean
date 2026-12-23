/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The angle `arctan w` of a small rotation

For `0 ≤ w ≤ 1` the angle `θ = arctan w` agrees with `w` up to `w³`, and `θ²` agrees with `w²` up to
`2 w⁴`. If `m` angles satisfy `m w² ≤ r`, then the errors of the second-order expansion of `m`
rotations by `θ` are of the order `w²`.

## Main declarations

* `Real.abs_arctan_sq_sub_sq_le`: `|(arctan w)² - w²| ≤ 2 w⁴`.
* `Real.mul_arctan_pow_add_le` and `Real.sq_arctan_sq_mul_sub_le`: the two error bounds.
-/

@[expose] public section

namespace Real

/-- The squares of `arctan w` and of `w` differ by at most `2 w⁴`. -/
theorem abs_arctan_sq_sub_sq_le (w : ℝ) : |arctan w ^ 2 - w ^ 2| ≤ 2 * w ^ 4 := by
  have h1 : |arctan w + w| ≤ 2 * |w| :=
    (abs_add_le _ _).trans (by linarith [abs_arctan_le_abs (x := w)])
  calc |arctan w ^ 2 - w ^ 2| = |arctan w - w| * |arctan w + w| := by rw [← abs_mul]; ring_nf
    _ ≤ |w| ^ 3 * (2 * |w|) := by gcongr; exact abs_arctan_sub_self_le w
    _ = 2 * w ^ 4 := by rw [← Even.pow_abs (by decide : Even 4) w]; ring

/-- The error of the second-order expansion of `m` rotations by the angle `arctan w`. -/
theorem mul_arctan_pow_add_le {m r w : ℝ} (hm : 0 ≤ m) (hw : |w| ≤ 1) (hmr : m * w ^ 2 ≤ r) :
    m * arctan w ^ 4 + m ^ 2 * arctan w ^ 6 + m * (arctan w - w) ^ 2 ≤ (2 * r + r ^ 2) * w ^ 2 := by
  have hr : 0 ≤ r := (by positivity : 0 ≤ m * w ^ 2).trans hmr
  have h2 : arctan w ^ 2 ≤ w ^ 2 := sq_le_sq.2 abs_arctan_le_abs
  have hw1 : w ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one w).2 hw
  have h3 : (arctan w - w) ^ 2 ≤ (w ^ 2) ^ 3 := by
    rw [← sq_abs, ← sq_abs w]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_arctan_sub_self_le w) 2).trans_eq (by ring)
  calc m * arctan w ^ 4 + m ^ 2 * arctan w ^ 6 + m * (arctan w - w) ^ 2
      = m * (arctan w ^ 2) ^ 2 + m ^ 2 * (arctan w ^ 2) ^ 3 + m * (arctan w - w) ^ 2 := by ring
    _ ≤ m * (w ^ 2) ^ 2 + m ^ 2 * (w ^ 2) ^ 3 + m * (w ^ 2) ^ 3 := by gcongr
    _ = (m * w ^ 2) * w ^ 2 + (m * w ^ 2) ^ 2 * w ^ 2 + (m * w ^ 2) * w ^ 2 * w ^ 2 := by ring
    _ ≤ r * w ^ 2 + r ^ 2 * w ^ 2 + r * w ^ 2 * 1 := by gcongr
    _ = (2 * r + r ^ 2) * w ^ 2 := by ring

/-- In the square of `w² S - c` with `|S| ≤ m D`, the factor `w²` can be replaced by `(arctan w)²`,
up to a factor `2` and an error of the order `w²`. -/
theorem sq_arctan_sq_mul_sub_le {m r w S D : ℝ} (hw : |w| ≤ 1) (hmr : m * w ^ 2 ≤ r)
    (hD : 0 ≤ D) (hS : |S| ≤ m * D) (c : ℝ) :
    (arctan w ^ 2 * S - c) ^ 2 ≤ 2 * (w ^ 2 * S - c) ^ 2 + 8 * (r * D) ^ 2 * w ^ 2 := by
  have hw1 : w ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one w).2 hw
  have h3 : |(arctan w ^ 2 - w ^ 2) * S| ≤ 2 * (r * D) * w ^ 2 := by
    calc |(arctan w ^ 2 - w ^ 2) * S| ≤ 2 * w ^ 4 * (m * D) := by
          rw [abs_mul]; gcongr; exact abs_arctan_sq_sub_sq_le w
      _ = 2 * (m * w ^ 2 * D) * w ^ 2 := by ring
      _ ≤ 2 * (r * D) * w ^ 2 := by gcongr
  have h5 : ((arctan w ^ 2 - w ^ 2) * S) ^ 2 ≤ 4 * (r * D) ^ 2 * w ^ 2 := by
    calc ((arctan w ^ 2 - w ^ 2) * S) ^ 2 ≤ (2 * (r * D) * w ^ 2) ^ 2 :=
          sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
      _ = 4 * (r * D) ^ 2 * w ^ 2 * w ^ 2 := by ring
      _ ≤ 4 * (r * D) ^ 2 * w ^ 2 * 1 := by gcongr
      _ = 4 * (r * D) ^ 2 * w ^ 2 := mul_one _
  calc (arctan w ^ 2 * S - c) ^ 2
      = ((w ^ 2 * S - c) + (arctan w ^ 2 - w ^ 2) * S) ^ 2 := by ring
    _ ≤ 2 * ((w ^ 2 * S - c) ^ 2 + ((arctan w ^ 2 - w ^ 2) * S) ^ 2) := add_sq_le
    _ ≤ 2 * (w ^ 2 * S - c) ^ 2 + 8 * (r * D) ^ 2 * w ^ 2 := by linarith

end Real
