/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The sequences `⌊n a⌋` and `⌈a n⌉`

Limits and increments of the sequences `n ↦ ⌊n a⌋₊` and `n ↦ ⌈a n⌉₊` for a number `a ≥ 0`.

* `Nat.floor_add_sub_floor_le_ceil`: `⌊x + y⌋₊ - ⌊x⌋₊ ≤ ⌈y⌉₊` for `x, y ≥ 0`.
* `nonneg_of_tendsto_natCast_div`: a limit of the ratios `M n / N n` is nonnegative.
* `tendsto_natFloor_mul_natCast_div`, `tendsto_natFloor_natCast_mul_div`: `⌊a n⌋₊ / n → a`.
* `tendsto_natCeil_mul_natCast_div`: `⌈a n⌉₊ / n → a`.
* `tendsto_natFloor_natCast_mul_one_add_sub_div`: `(⌊n (1 + a)⌋₊ - n) / ⌊n (1 + a)⌋₊ → a / (1 + a)`.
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

/-- **A limit of ratios of natural numbers is nonnegative.** So `0 ≤ a` follows from `M n / n → a`
and is not needed as a hypothesis. -/
theorem nonneg_of_tendsto_natCast_div [TopologicalSpace K] [OrderClosedTopology K] {ι : Type*}
    {l : Filter ι} [l.NeBot] {m n : ι → ℕ} {a : K}
    (h : Tendsto (fun i => (m i : K) / n i) l (𝓝 a)) : 0 ≤ a :=
  ge_of_tendsto' h fun _ => by positivity

/-- `⌊a n⌋₊ / n → a` for `a ≥ 0`: Mathlib's `tendsto_nat_floor_mul_div_atTop` along the integers. -/
theorem tendsto_natFloor_mul_natCast_div [TopologicalSpace K] [OrderTopology K] [Archimedean K]
    {a : K} (ha : 0 ≤ a) : Tendsto (fun n : ℕ => (⌊a * n⌋₊ : K) / n) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

/-- `⌊n a⌋₊ / n → a` for `a ≥ 0`, with the integer on the left. -/
theorem tendsto_natFloor_natCast_mul_div [TopologicalSpace K] [OrderTopology K] [Archimedean K]
    {a : K} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊(n : K) * a⌋₊ : K) / n) atTop (𝓝 a) :=
  (tendsto_natFloor_mul_natCast_div ha).congr fun n => by rw [mul_comm]

/-- `⌈a n⌉₊ / n → a` for `a ≥ 0`: Mathlib's `tendsto_nat_ceil_mul_div_atTop` along the integers. -/
theorem tendsto_natCeil_mul_natCast_div [TopologicalSpace K] [OrderTopology K] [Archimedean K]
    {a : K} (ha : 0 ≤ a) : Tendsto (fun n : ℕ => (⌈a * n⌉₊ : K) / n) atTop (𝓝 a) :=
  (tendsto_nat_ceil_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

/-- `(⌊n (1 + a)⌋₊ - n) / ⌊n (1 + a)⌋₊ → a / (1 + a)` for `a ≥ 0`. -/
theorem tendsto_natFloor_natCast_mul_one_add_sub_div [TopologicalSpace K] [OrderTopology K]
    [Archimedean K] {a : K} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => ((⌊(n : K) * (1 + a)⌋₊ - n : ℕ) : K) / ⌊(n : K) * (1 + a)⌋₊) atTop
      (𝓝 (a / (1 + a))) := by
  have h := (tendsto_const_nhds (x := (1 : K))).sub
    ((tendsto_natFloor_natCast_mul_div (by positivity : 0 ≤ 1 + a)).inv₀ (by positivity))
  rw [show (1 : K) - (1 + a)⁻¹ = a / (1 + a) by field_simp; ring] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have hM : n ≤ ⌊(n : K) * (1 + a)⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right ha))
  have hM0 : (⌊(n : K) * (1 + a)⌋₊ : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  beta_reduce
  rw [Nat.cast_sub hM, sub_div, div_self hM0, inv_div]

/-- `⌊n a⌋₊ → ∞` for `a > 0`. -/
theorem tendsto_natFloor_natCast_mul_atTop [Archimedean K] {a : K} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ⌊(n : K) * a⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
