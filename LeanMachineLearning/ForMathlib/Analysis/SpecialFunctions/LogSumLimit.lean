/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn

/-!
# The exponential growth rate of a sum over a grid

Let `φ` be continuous within `[-1, 1]` at `t₀ ∈ [-1, 1]`, and let `Z N` satisfy, for `N ≥ 1`,

* `Z N ≤ (N + 1) exp (N φ t₀)`,
* `exp (N φ ((2 j - N) / N)) ≤ L √N Z N` for every `j ≤ N`.

(When `t₀` maximizes `φ` the first bound follows from a bound on the exponent.) Then
`N⁻¹ log (Z N) → φ t₀` (the Laplace principle on the grid `{(2 j - N) / N}`; Talagrand,
Section 4.1, (4.7)).
-/

@[expose] public section

open Filter Topology Set

/-- **Logarithmic sum limit.** See the module docstring. -/
theorem tendsto_inv_mul_log_of_le_of_le_sqrt_mul {φ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1)
    (hφ : ContinuousWithinAt φ (Icc (-1) 1) t₀)
    {Z : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hup : ∀ N : ℕ, 0 < N → Z N ≤ (N + 1) * Real.exp (N * φ t₀))
    (hlow : ∀ N j : ℕ, 0 < N → j ≤ N →
      Real.exp (N * φ ((2 * (j : ℝ) - N) / N)) ≤ L * √(N : ℝ) * Z N) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (Z N)) atTop (𝓝 (φ t₀)) := by
  -- the grid point closest to `t₀` from below
  let j : ℕ → ℕ := fun N => ⌊(N : ℝ) * (1 + t₀) / 2⌋₊
  have hj_le : ∀ N : ℕ, j N ≤ N := fun N => Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [ht₀.2])
  have hj_lo : ∀ N : ℕ, ((j N : ℕ) : ℝ) ≤ (N : ℝ) * (1 + t₀) / 2 := fun N =>
    Nat.floor_le (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith [ht₀.1])
  have hj_hi : ∀ N : ℕ, (N : ℝ) * (1 + t₀) / 2 < (j N : ℕ) + 1 := fun N => Nat.lt_floor_add_one _
  set s : ℕ → ℝ := fun N => (2 * ((j N : ℕ) : ℝ) - N) / N with hs
  have hs_mem : ∀ N : ℕ, 0 < N → s N ∈ Icc (-1 : ℝ) 1 := fun N hN => by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h0 : (0 : ℝ) ≤ ((j N : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((j N : ℕ) : ℝ) ≤ N := by exact_mod_cast hj_le N
    refine ⟨?_, ?_⟩
    · rw [hs, le_div_iff₀ hNr]; linarith
    · rw [hs, div_le_one hNr]; linarith
  have hs_close : ∀ N : ℕ, 0 < N → |s N - t₀| ≤ 2 / N := fun N hN => by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := hj_lo N
    have h2 := hj_hi N
    have hsN : s N - t₀ = (2 * ((j N : ℕ) : ℝ) - N * (1 + t₀)) / N := by
      rw [hs]; field_simp; ring
    rw [hsN, abs_div, abs_of_pos hNr, div_le_div_iff_of_pos_right hNr, abs_le]
    constructor <;> linarith
  -- convergence of the grid points to `t₀` inside `[-1, 1]`
  have hs_tendsto : Tendsto s atTop (𝓝[Icc (-1 : ℝ) 1] t₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_gt_atTop 0).mono fun N hN => hs_mem N hN⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg)
      ((eventually_gt_atTop 0).mono fun N hN => ?_) (tendsto_const_div_atTop_nhds_zero_nat 2)
    rw [Real.dist_eq]; exact hs_close N hN
  have hφs : Tendsto (fun N => φ (s N)) atTop (𝓝 (φ t₀)) :=
    hφ.tendsto.comp hs_tendsto
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / N) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact (by simpa using this.comp tendsto_natCast_atTop_atTop :
      Tendsto ((fun x : ℝ => Real.log x / x) ∘ Nat.cast) atTop (𝓝 0))
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) := by
    simpa using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hlower : Tendsto (fun N : ℕ => φ (s N) - (Real.log L * (1 / N) + Real.log (N : ℝ) / N / 2))
      atTop (𝓝 (φ t₀)) := by
    have := hφs.sub (((hinv.const_mul (Real.log L)).add (hlog.div_const 2)))
    simpa using this
  have hupper : Tendsto (fun N : ℕ => Real.log 2 * (1 / N) + Real.log (N : ℝ) / N + φ t₀)
      atTop (𝓝 (φ t₀)) := by
    have := ((hinv.const_mul (Real.log 2)).add hlog).add_const (φ t₀)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hLpos : 0 < L * √(N : ℝ) := by positivity
    have hZpos : 0 < Z N := by
      have h := hlow N 0 hN (Nat.zero_le N)
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hLpos.le hneg, Real.exp_pos
        ((N : ℝ) * φ ((2 * ((0 : ℕ) : ℝ) - N) / N))]
    have h1 := hlow N (j N) hN (hj_le N)
    have h2 : (N : ℝ) * φ (s N) ≤ Real.log L + Real.log (N : ℝ) / 2 + Real.log (Z N) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp, Real.log_mul hLpos.ne' hZpos.ne', Real.log_mul hL.ne' (by positivity),
        Real.log_sqrt hNr.le] at this
      linarith
    calc φ (s N) - (Real.log L * (1 / N) + Real.log (N : ℝ) / N / 2)
        = (N : ℝ)⁻¹ * (N * φ (s N) - (Real.log L + Real.log (N : ℝ) / 2)) := by
          field_simp
      _ ≤ (N : ℝ)⁻¹ * Real.log (Z N) := by gcongr; linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hLpos : 0 < L * √(N : ℝ) := by positivity
    have hZpos : 0 < Z N := by
      have h := hlow N 0 hN (Nat.zero_le N)
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hLpos.le hneg, Real.exp_pos
        ((N : ℝ) * φ ((2 * ((0 : ℕ) : ℝ) - N) / N))]
    have h1 := hup N hN
    have h3 : Real.log (Z N) ≤ Real.log 2 + Real.log (N : ℝ) + N * φ t₀ := by
      have h4 := Real.log_le_log hZpos h1
      have h5 : ((N : ℝ) + 1) ≤ 2 * N := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h4
      have h6 := Real.log_le_log (by positivity) h5
      rw [Real.log_mul (by norm_num) hNr.ne'] at h6
      linarith
    calc (N : ℝ)⁻¹ * Real.log (Z N)
        ≤ (N : ℝ)⁻¹ * (Real.log 2 + Real.log (N : ℝ) + N * φ t₀) := by gcongr
      _ = Real.log 2 * (1 / N) + Real.log (N : ℝ) / N + φ t₀ := by field_simp
