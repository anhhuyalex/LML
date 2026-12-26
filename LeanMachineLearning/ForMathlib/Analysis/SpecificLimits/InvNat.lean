/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of continuous functions of `1 / n`

Many limits `n → ∞` are obtained by writing the term as `g (1 / n)` for a function `g` continuous
at `0` (a rational function of `n` divided through by its leading power). In particular `a n → 0`
if `n * a n` converges (`tendsto_zero_of_tendsto_natCast_mul`), and then `k * a (k + K)` has the
same limit (`tendsto_natCast_mul_comp_add`). The error terms `K / √(n + b)` of many finite-size
bounds tend to zero (`tendsto_const_div_sqrt_natCast_add`).
-/

public section

open Filter Topology

/-- **Limit of a function of `1 / n`.** If `n i → ∞` along `l`, `g` is continuous at `0` with
`g 0 = L`, and `f i = g (1 / n i)` eventually along `l`, then `f i → L`. -/
theorem tendsto_of_eventually_eq_comp_one_div {ι 𝕜 X : Type*} [DivisionSemiring 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] [TopologicalSpace X] {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) {g : 𝕜 → X} {L : X} (hg : ContinuousAt g 0) (hL : g 0 = L)
    {f : ι → X} (h : ∀ᶠ i in l, g (1 / n i) = f i) : Tendsto f l (𝓝 L) :=
  hL ▸ (hg.tendsto.comp (tendsto_one_div_atTop_nhds_zero_nat.comp hn)).congr' h

/-- If `n * a n` converges, then `a n → 0`. -/
theorem tendsto_zero_of_tendsto_natCast_mul {𝕜 : Type*} [DivisionSemiring 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] [ContinuousMul 𝕜] {a : ℕ → 𝕜} {c : 𝕜}
    (h : Tendsto (fun n : ℕ => (n : 𝕜) * a n) atTop (𝓝 c)) : Tendsto a atTop (𝓝 0) := by
  have h0 := tendsto_inv_atTop_nhds_zero_nat.mul h
  rw [zero_mul] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

/-- **Shifting the index keeps the limit of `n * a n`.** If `n * a n → c`, then also
`k * a (k + K) → c`. -/
theorem tendsto_natCast_mul_comp_add {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousSMul ℚ≥0 𝕜] {a : ℕ → 𝕜} {c : 𝕜}
    (h : Tendsto (fun n : ℕ => (n : 𝕜) * a n) atTop (𝓝 c)) (K : ℕ) :
    Tendsto (fun k : ℕ => (k : 𝕜) * a (k + K)) atTop (𝓝 c) := by
  have h0 := ((tendsto_zero_of_tendsto_natCast_mul h).comp (tendsto_add_atTop_nat K)).const_mul
    (K : 𝕜)
  rw [mul_zero] at h0
  have h1 := (h.comp (tendsto_add_atTop_nat K)).sub h0
  rw [sub_zero] at h1
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, Nat.cast_add, add_mul, add_sub_cancel_right]

/-- The error terms `K / √(n + b)` tend to zero. -/
theorem tendsto_const_div_sqrt_natCast_add (K b : ℝ) :
    Tendsto (fun n : ℕ => K / √((n : ℝ) + b)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
