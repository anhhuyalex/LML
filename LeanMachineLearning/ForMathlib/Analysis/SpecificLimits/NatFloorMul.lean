/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The sequence `⌊n a⌋`

Limits and increments of the sequence `n ↦ ⌊n a⌋₊` for a number `a ≥ 0`.

* `Nat.floor_add_sub_floor_le_ceil`: `⌊x + y⌋₊ - ⌊x⌋₊ ≤ ⌈y⌉₊` for `x, y ≥ 0`.
* `tendsto_natFloor_natCast_mul_div`: `⌊n a⌋₊ / n → a`.
* `tendsto_natFloor_natCast_mul_atTop`: `⌊n a⌋₊ → ∞` for `a > 0`.
-/

public section

open Filter Topology

/-- The floor of a sum exceeds the floor of the first term by at most the ceiling of the second. -/
theorem Nat.floor_add_sub_floor_le_ceil {K : Type*} [Semiring K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌊x + y⌋₊ - ⌊x⌋₊ ≤ ⌈y⌉₊ := by
  have h : ⌊x + y⌋₊ < ⌊x⌋₊ + 1 + ⌈y⌉₊ := (Nat.floor_lt (add_nonneg hx hy)).2 (by
    push_cast
    exact add_lt_add_of_lt_of_le (Nat.lt_floor_add_one x) (Nat.le_ceil y))
  omega

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- `⌊n a⌋₊ / n → a` for `a ≥ 0`: Mathlib's `tendsto_nat_floor_mul_div_atTop` along the integers. -/
theorem tendsto_natFloor_natCast_mul_div [TopologicalSpace K] [OrderTopology K] [Archimedean K]
    {a : K} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊(n : K) * a⌋₊ : K) / n) atTop (𝓝 a) :=
  ((tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop).congr fun n => by
    rw [Function.comp_apply, mul_comm]

/-- `⌊n a⌋₊ → ∞` for `a > 0`. -/
theorem tendsto_natFloor_natCast_mul_atTop [Archimedean K] {a : K} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ⌊(n : K) * a⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
