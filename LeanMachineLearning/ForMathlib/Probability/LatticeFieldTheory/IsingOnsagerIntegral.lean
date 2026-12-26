/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.IntegralLogSubCos
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RiemannSumTagged

/-!
# Onsager's integral as a limit of momentum sums

The free energy per site of the infinitely long Ising cylinder of row length `q + q` converges, as
`q → ∞`, to
`log 2 + 1 / (8 π²) ∫∫ log (cosh 2K₁ cosh 2K₂ - sinh 2K₁ cos θ - sinh 2K₂ cos φ) dφ dθ`.

## Main results

* `Ising.tendsto_momentum_sum_onsager`: the limit, for all real couplings.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117–149.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace Ising

/-- The critical inequality `sinh 2K₂ ≤ cosh 2K₁ cosh 2K₂ - sinh 2K₁ cos θ` behind Onsager's
integrand; equality can occur only when `sinh 2K₁ sinh 2K₂ = ±1`. -/
theorem abs_sinh_le_cosh_mul_cosh_sub (x y θ : ℝ) :
    |sinh y| ≤ cosh x * cosh y - sinh x * cos θ := by
  have h1 : |sinh x| + |sinh y| ≤ cosh x * cosh y := by
    refine le_of_sq_le_sq ?_ (mul_pos (cosh_pos _) (cosh_pos _)).le
    rw [mul_pow, cosh_sq, cosh_sq]
    nlinarith [sq_nonneg (|sinh x| * |sinh y| - 1), sq_abs (sinh x), sq_abs (sinh y)]
  have h2 : sinh x * cos θ ≤ |sinh x| :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ))
  linarith

/-- The logarithm of the top eigenvalue of one momentum, as an integral over the second angle. -/
private lemma log_top_eigenvalue (K₁ K₂ θ : ℝ) :
    let A := cosh (2 * K₁) * cosh (2 * K₂) - sinh (2 * K₁) * cos θ
    let T := (1 + tanh K₂ ^ 2) * cosh (2 * K₁) - (1 - tanh K₂ ^ 2) * sinh (2 * K₁) * cos θ
    0 < (T + √(T ^ 2 - 4 * tanh K₂ ^ 2)) / 2 ∧
      log ((T + √(T ^ 2 - 4 * tanh K₂ ^ 2)) / 2) =
        (∫ φ in (0 : ℝ)..2 * π, log (A - sinh (2 * K₂) * cos φ)) / (2 * π) -
          2 * log (cosh K₂) := by
  intro A T
  set c := cosh K₂ with hc
  have hc0 : 0 < c := cosh_pos _
  have hBA : |sinh (2 * K₂)| ≤ A := abs_sinh_le_cosh_mul_cosh_sub _ _ _
  have hC : cosh (2 * K₂) = c ^ 2 + sinh K₂ ^ 2 := cosh_two_mul _
  have hS : sinh (2 * K₂) = 2 * sinh K₂ * c := sinh_two_mul _
  have h1 : c ^ 2 - sinh K₂ ^ 2 = 1 := cosh_sq_sub_sinh_sq _
  have hTA : T = A / c ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hc0.ne')]
    simp only [T, A, hC]
    rw [tanh_eq_sinh_div_cosh, ← hc]
    field_simp
    linear_combination (-(sinh (2 * K₁) * cos θ)) * h1
  have hdisc : T ^ 2 - 4 * tanh K₂ ^ 2 = (A ^ 2 - sinh (2 * K₂) ^ 2) / (c ^ 2) ^ 2 := by
    rw [hTA, hS, tanh_eq_sinh_div_cosh, ← hc]
    field_simp
    ring
  have hroot : (T + √(T ^ 2 - 4 * tanh K₂ ^ 2)) / 2 =
      (A + √(A ^ 2 - sinh (2 * K₂) ^ 2)) / 2 / c ^ 2 := by
    rw [hdisc, sqrt_div' _ (sq_nonneg _), sqrt_sq (sq_nonneg c), hTA]
    ring
  have hA : 0 < A := by
    have hB : |sinh (2 * K₁)| < cosh (2 * K₁) := by
      refine abs_lt_of_sq_lt_sq ?_ (cosh_pos _).le
      rw [cosh_sq]
      exact lt_add_one _
    have h2 : sinh (2 * K₁) * cos θ ≤ |sinh (2 * K₁)| :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ))
    have h3 : cosh (2 * K₁) ≤ cosh (2 * K₁) * cosh (2 * K₂) :=
      le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)
    simp only [A]
    linarith
  have hr : 0 < (A + √(A ^ 2 - sinh (2 * K₂) ^ 2)) / 2 :=
    half_pos (add_pos_of_pos_of_nonneg hA (sqrt_nonneg _))
  rw [hroot, integral_log_sub_mul_cos hBA, mul_div_cancel_left₀ _ two_pi_pos.ne']
  refine ⟨div_pos hr (pow_pos hc0 2), ?_⟩
  rw [log_div hr.ne' (pow_ne_zero 2 hc0.ne'), log_pow, Nat.cast_ofNat]

/-- Twice the integral over half a period, for a continuous function of `cos θ`. -/
private lemma integral_comp_cos_two_pi {g : ℝ → ℝ} (hg : Continuous fun θ ↦ g (cos θ)) :
    ∫ θ in (0 : ℝ)..2 * π, g (cos θ) = 2 * ∫ θ in (0 : ℝ)..π, g (cos θ) := by
  have h : ∫ θ in π..2 * π, g (cos θ) = ∫ θ in (0 : ℝ)..π, g (cos θ) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun θ ↦ g (cos θ)) (2 * π)
    simp only [cos_two_pi_sub, sub_zero] at h1
    rw [h1, two_mul, add_sub_cancel_right]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), h, two_mul]

/-- **The momentum sums of the Ising cylinder converge to Onsager's integral.** -/
theorem tendsto_momentum_sum_onsager (K₁ K₂ : ℝ) :
    Tendsto (fun q : ℕ ↦ log (2 * cosh K₂) + (∑ p ∈ Finset.range q,
        let θ : ℝ := (2 * p + 1) * π / (q + q : ℕ)
        let T := (1 + tanh K₂ ^ 2) * cosh (2 * K₁) - (1 - tanh K₂ ^ 2) * sinh (2 * K₁) * cos θ
        log ((T + √(T ^ 2 - 4 * tanh K₂ ^ 2)) / 2)) / (q + q : ℕ)) atTop
      (𝓝 (log 2 + (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
        log (cosh (2 * K₁) * cosh (2 * K₂) - sinh (2 * K₁) * cos θ - sinh (2 * K₂) * cos φ)) /
          (8 * π ^ 2))) := by
  set f : ℝ → ℝ := fun θ ↦
    let T := (1 + tanh K₂ ^ 2) * cosh (2 * K₁) - (1 - tanh K₂ ^ 2) * sinh (2 * K₁) * cos θ
    log ((T + √(T ^ 2 - 4 * tanh K₂ ^ 2)) / 2) with hf
  set g : ℝ → ℝ := fun x ↦ ∫ φ in (0 : ℝ)..2 * π,
    log (cosh (2 * K₁) * cosh (2 * K₂) - sinh (2 * K₁) * x - sinh (2 * K₂) * cos φ) with hg
  have hfg (θ : ℝ) : f θ = g (cos θ) / (2 * π) - 2 * log (cosh K₂) :=
    (log_top_eigenvalue K₁ K₂ θ).2
  have hfc : Continuous f := by
    refine Continuous.log ?_ fun θ ↦ (log_top_eigenvalue K₁ K₂ θ).1.ne'
    fun_prop
  have hgc : Continuous fun θ ↦ g (cos θ) := by
    have : (fun θ ↦ g (cos θ)) = fun θ ↦ 2 * π * (f θ + 2 * log (cosh K₂)) := by
      funext θ
      rw [hfg, sub_add_cancel, mul_div_cancel₀ _ two_pi_pos.ne']
    rw [this]
    fun_prop
  have hlim := tendsto_sum_smul_midpoint_intervalIntegral pi_pos.le hfc.continuousOn
  have hint : ∫ θ in (0 : ℝ)..π, f θ =
      (∫ θ in (0 : ℝ)..π, g (cos θ)) / (2 * π) - π * (2 * log (cosh K₂)) := by
    simp_rw [hfg]
    rw [intervalIntegral.integral_sub ((hgc.div_const _).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have hval : log (2 * cosh K₂) + (∫ θ in (0 : ℝ)..π, f θ) / (2 * π) =
      log 2 + (∫ θ in (0 : ℝ)..2 * π, g (cos θ)) / (8 * π ^ 2) := by
    rw [hint, integral_comp_cos_two_pi hgc, log_mul two_ne_zero (cosh_pos _).ne']
    field_simp
    ring
  change Tendsto _ atTop (𝓝 (log 2 + (∫ θ in (0 : ℝ)..2 * π, g (cos θ)) / (8 * π ^ 2)))
  rw [← hval]
  refine ((hlim.div_const (2 * π)).const_add _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  congr 1
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hθ : (0 : ℝ) + (p + 1 / 2) * ((π - 0) / q) = (2 * p + 1) * π / (q + q : ℕ) := by
    push_cast
    field_simp
    ring
  rw [hθ, sub_zero, smul_eq_mul]
  change π / q * f ((2 * p + 1) * π / (q + q : ℕ)) / (2 * π) =
    f ((2 * p + 1) * π / (q + q : ℕ)) / (q + q : ℕ)
  push_cast
  field_simp
  ring

end Ising
