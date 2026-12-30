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
# The exponential growth rate of a sum with one dominant term

Let `φ` be a real function on a topological space `E`, continuous within a set `S` at `t₀`, and let
`Z N` be reals such that, for `N ≥ 1`,

* `Z N ≤ (N + 1) exp (N φ t₀)`, and
* `exp (N φ (s N)) ≤ L √N Z N` for a sequence `s N` with `s N → t₀` within `S`.

Then `N⁻¹ log (Z N) → φ t₀` (the Laplace principle for a sum of `N + 1` terms; Talagrand,
Section 4.1, (4.7)). The upper bound is typically a bound on every term of the sum by
`exp (N φ t₀)` and the lower bound keeps one term.
-/

@[expose] public section

open Filter Topology Set

/-- `log N / N → 0` along the natural numbers. -/
theorem tendsto_log_natCast_div_natCast :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / N) atTop (𝓝 0) := by
  have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact (by simpa using this.comp tendsto_natCast_atTop_atTop :
    Tendsto ((fun x : ℝ => Real.log x / x) ∘ Nat.cast) atTop (𝓝 0))

/-- `log (a N + b) / N → 0` along the natural numbers, for `a > 0` and any `b`. -/
theorem tendsto_log_mul_natCast_add_div_natCast {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun N : ℕ => Real.log (a * N + b) / N) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop a⁻¹ (-(a⁻¹ * b)) 1 (inv_pos.2 ha).ne').comp
    (tendsto_atTop_add_const_right atTop b (tendsto_natCast_atTop_atTop.const_mul_atTop ha))
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, pow_one, mul_add, inv_mul_cancel_left₀ ha.ne',
    add_neg_cancel_right]

/-- `log (L √N) / N → 0` along the natural numbers, for any constant `L` (for `L = 0` the
sequence is `0`, since `Real.log 0 = 0`; a negative `L` acts as `|L|`). -/
theorem tendsto_log_mul_sqrt_natCast_div_natCast (L : ℝ) :
    Tendsto (fun N : ℕ => Real.log (L * √(N : ℝ)) / N) atTop (𝓝 0) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) := by
    simpa using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have h := (hinv.const_mul (Real.log L)).add (tendsto_log_natCast_div_natCast.div_const 2)
  rw [mul_zero, zero_add, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [Real.log_mul hL (Real.sqrt_pos.2 hNr).ne', Real.log_sqrt hNr.le]
  field_simp

/-- **Logarithmic sum limit.** See the module docstring. -/
theorem tendsto_inv_mul_log_of_le_of_le_sqrt_mul {E : Type*} [TopologicalSpace E] {S : Set E}
    {φ : E → ℝ} {t₀ : E} (hφ : ContinuousWithinAt φ S t₀) {s : ℕ → E}
    (hs : Tendsto s atTop (𝓝[S] t₀)) {Z : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hup : ∀ N : ℕ, 0 < N → Z N ≤ (N + 1) * Real.exp (N * φ t₀))
    (hlow : ∀ N : ℕ, 0 < N → Real.exp (N * φ (s N)) ≤ L * √(N : ℝ) * Z N) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (Z N)) atTop (𝓝 (φ t₀)) := by
  have hφs : Tendsto (fun N => φ (s N)) atTop (𝓝 (φ t₀)) := hφ.tendsto.comp hs
  have hlog := tendsto_log_natCast_div_natCast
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
  have hZpos : ∀ N : ℕ, 0 < N → 0 < Z N := fun N hN => by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hLpos : 0 < L * √(N : ℝ) := by positivity
    have h := hlow N hN
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hLpos.le hneg, Real.exp_pos ((N : ℝ) * φ (s N))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hLpos : 0 < L * √(N : ℝ) := by positivity
    have h2 : (N : ℝ) * φ (s N) ≤ Real.log L + Real.log (N : ℝ) / 2 + Real.log (Z N) := by
      have := Real.log_le_log (Real.exp_pos _) (hlow N hN)
      rw [Real.log_exp, Real.log_mul hLpos.ne' (hZpos N hN).ne',
        Real.log_mul hL.ne' (by positivity), Real.log_sqrt hNr.le] at this
      linarith
    calc φ (s N) - (Real.log L * (1 / N) + Real.log (N : ℝ) / N / 2)
        = (N : ℝ)⁻¹ * (N * φ (s N) - (Real.log L + Real.log (N : ℝ) / 2)) := by
          field_simp
      _ ≤ (N : ℝ)⁻¹ * Real.log (Z N) := by gcongr; linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h3 : Real.log (Z N) ≤ Real.log 2 + Real.log (N : ℝ) + N * φ t₀ := by
      have h4 := Real.log_le_log (hZpos N hN) (hup N hN)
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
