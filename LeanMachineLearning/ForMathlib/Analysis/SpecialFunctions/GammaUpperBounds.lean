/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Upper bounds for the Gamma function

## Main results

* `Real.Gamma_add_one_le_rpow_self`: `Γ(x + 1) ≤ x ^ x` for `x ≥ 1`.
* `Real.log_Gamma_one_sub_le`: `log Γ(1 - l) ≤ γ l + (π² / 6) l² / (2 (1 - l))` for `0 ≤ l < 1`. In
  the limit formula of Euler for `Γ(1 - l)`, each term `-log (1 - l / j)` is at most
  `l / j + (l / j)² / (2 (1 - l))`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 2.8, 2.21 and 2.28.
-/

public section

open Filter Set
open scoped Topology Nat

namespace Real

/-- `Γ(x + 1) ≤ x ^ x` for real `x ≥ 1`. -/
theorem Gamma_add_one_le_rpow_self {x : ℝ} (hx : 1 ≤ x) : Gamma (x + 1) ≤ x ^ x := by
  suffices h : ∀ n : ℕ, ∀ x ∈ Icc (1 : ℝ) 2, Gamma (x + n + 1) ≤ (x + n) ^ (x + n) by
    have hf := Nat.floor_le (sub_nonneg.2 hx)
    have hf' := Nat.lt_floor_add_one (x - 1)
    have h1 := h ⌊x - 1⌋₊ (x - ⌊x - 1⌋₊) ⟨by linarith, by linarith⟩
    rwa [sub_add_cancel] at h1
  intro n x hx
  induction n with
  | zero =>
    have hx0 : 0 < x := one_pos.trans_le hx.1
    rw [Nat.cast_zero, add_zero, Gamma_add_one hx0.ne']
    exact (mul_le_of_le_one_right hx0.le (Gamma_le_one_of_mem_Icc hx)).trans
      (self_le_rpow_of_one_le hx.1 hx.1)
  | succ n ih =>
    have hy : 0 < x + n := by linarith [hx.1, n.cast_nonneg (α := ℝ)]
    have h1 : x + (n + 1 : ℕ) = x + n + 1 := by
      push_cast
      ring
    rw [h1, Gamma_add_one (by positivity), rpow_add_one (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right (ih.trans ?_) (by positivity)
    exact rpow_le_rpow hy.le (by linarith) hy.le

/-- `-log (1 - u) ≤ u + u² / (2 (1 - l))` for `0 ≤ u ≤ l < 1`. The case `l = u` is the first
inequality of Exercise 2.8 of Boucheron, Lugosi and Massart. It is `y ≤ sinh y` for
`y = -log (1 - u)`. -/
theorem neg_log_one_sub_le {u l : ℝ} (hu : 0 ≤ u) (hul : u ≤ l) (hl : l < 1) :
    -log (1 - u) ≤ u + u ^ 2 / (2 * (1 - l)) := by
  have hu1 : 0 < 1 - u := by linarith
  have h := self_le_sinh_iff.2 (log_nonneg ((one_le_inv₀ hu1).2 (sub_le_self 1 hu)))
  rw [sinh_log (inv_pos.2 hu1), log_inv, inv_inv] at h
  have h2 : ((1 - u)⁻¹ - (1 - u)) / 2 = u + u ^ 2 / (2 * (1 - u)) := by
    field_simp
    ring
  rw [h2] at h
  refine h.trans (add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg u) ?_ ?_) u) <;> linarith

/-- **The logarithm of the Gamma function below `1`**: with the Euler–Mascheroni constant `γ`,
`log Γ(1 - l) ≤ γ l + (π² / 6) l² / (2 (1 - l))` for `0 ≤ l < 1`. -/
theorem log_Gamma_one_sub_le {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) :
    log (Gamma (1 - l)) ≤
      eulerMascheroniConstant * l + π ^ 2 / 6 * l ^ 2 / (2 * (1 - l)) := by
  have h1 := BohrMollerup.tendsto_log_gamma (sub_pos.2 hl1)
  have h2 : Tendsto (fun n : ℕ ↦ l * (harmonic (n + 1) - log ((n + 1 : ℕ) : ℝ)) +
      π ^ 2 / 6 * l ^ 2 / (2 * (1 - l)) + l * (log (n + 1) - log n)) atTop
      (𝓝 (l * eulerMascheroniConstant + π ^ 2 / 6 * l ^ 2 / (2 * (1 - l)) + l * 0)) :=
    ((((tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1))).const_mul l).add_const _).add
      (tendsto_log_nat_add_one_sub_log.const_mul l)
  refine (le_of_tendsto_of_tendsto h1 h2 ?_).trans_eq (by ring)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hlf : log (n + 1).factorial = ∑ j ∈ Finset.range (n + 1), log (j + 1 : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      log_prod fun j _ ↦ by positivity]
    push_cast
    rfl
  have hfac : log (n + 1).factorial = log (n + 1) + log n.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    rfl
  have hterm (j : ℕ) : log (j + 1 : ℝ) - log (1 - l + j) ≤
      l * (j + 1 : ℝ)⁻¹ + 1 / ((j + 1 : ℕ) : ℝ) ^ 2 * (l ^ 2 / (2 * (1 - l))) := by
    have hj : (0 : ℝ) < j + 1 := by positivity
    have h := neg_log_one_sub_le (div_nonneg hl hj.le) (div_le_self hl (by simp)) hl1
    have h3 : 1 - l / (j + 1) = (1 - l + j) / (j + 1) := by
      field_simp
      ring
    rw [h3, log_div (by linarith [sub_pos.2 hl1, j.cast_nonneg (α := ℝ)]) hj.ne', neg_sub] at h
    refine h.trans_eq ?_
    push_cast
    field_simp
  have hz : ∑ j ∈ Finset.range (n + 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ π ^ 2 / 6 := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    exact sum_le_hasSum _ (fun j _ ↦ by positivity) h
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (n + 1)) ↦ hterm j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    at hs
  rw [← hlf] at hs
  have hz' := mul_le_mul_of_nonneg_right hz
    (div_nonneg (sq_nonneg l) (mul_pos two_pos (sub_pos.2 hl1)).le)
  have hH : ((harmonic (n + 1) : ℚ) : ℝ) = ∑ j ∈ Finset.range (n + 1), (j + 1 : ℝ)⁻¹ := by
    simp [harmonic]
  rw [BohrMollerup.logGammaSeq, hH]
  push_cast
  have hlog : log n ≤ log (n + 1) := log_le_log (by positivity) (by linarith)
  rw [mul_div_assoc]
  linarith

end Real
