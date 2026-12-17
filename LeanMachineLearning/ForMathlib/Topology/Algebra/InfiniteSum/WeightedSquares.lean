/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute summability from a weighted sum of squares

If `∑ u i * β i ^ 2 < ∞` for positive weights `u i` with `∑ (u i)⁻¹ < ∞`, the family `β` is
absolutely summable. An example is `u p = 2 ^ p`.
-/

@[expose] public section

/-- If `∑ u i * β i ^ 2 < ∞` for positive weights with `∑ (u i)⁻¹ < ∞`, then `∑ |β i| < ∞`, since
`|β i| ≤ (u i * β i ^ 2 + (u i)⁻¹) / 2`. -/
theorem Summable.abs_of_mul_sq {ι : Type*} {u β : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hu' : Summable fun i => (u i)⁻¹) (h : Summable fun i => u i * β i ^ 2) :
    Summable fun i => |β i| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_)
    ((h.add hu').mul_left (1 / 2))
  have hi := hu i
  have h1 : 0 ≤ (u i)⁻¹ * (u i * |β i| - 1) ^ 2 := by positivity
  have h2 : (u i)⁻¹ * (u i * |β i| - 1) ^ 2 = u i * β i ^ 2 - 2 * |β i| + (u i)⁻¹ := by
    rw [← sq_abs (β i)]; field_simp; ring
  linarith
