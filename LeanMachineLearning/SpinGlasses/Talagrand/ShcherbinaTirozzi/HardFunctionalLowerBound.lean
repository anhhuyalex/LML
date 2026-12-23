/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintStability

/-!
# The replica-symmetric value of the hard constraints is bounded below

At the critical point of the replica-symmetric functional of the hard constraint, the value of the
functional is at least `-C`, where `C` depends only on the compact set of the parameters. The load
is less than two.

## Main results

* `SpinGlasses.exists_neg_le_shcherbinaTirozziHardFunctional`: the lower bound.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, Section 3.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace SpinGlasses

/-- The mean of `(1 + |z|) ^ 2` for a standard Gaussian variable. -/
private theorem integrable_and_integral_one_add_abs_sq_le :
    Integrable (fun z : ℝ => (1 + |z|) ^ 2) (gaussianReal 0 1) ∧
      ∫ z, (1 + |z|) ^ 2 ∂gaussianReal 0 1 ≤ 4 := by
  have hi : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hle (z : ℝ) : (1 + |z|) ^ 2 ≤ 2 + 2 * z ^ 2 := by
    linarith only [sq_nonneg (1 - |z|), sq_abs z]
  have hi2 : Integrable (fun z : ℝ => 2 + 2 * z ^ 2) (gaussianReal 0 1) :=
    (integrable_const _).add (hi.const_mul 2)
  refine ⟨hi2.mono' (by fun_prop) (ae_of_all _ fun z => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle z
  · have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at this
      simpa using this
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hi2
      (ae_of_all _ hle)).trans_eq ?_
    rw [integral_add (integrable_const _) (hi.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul, h2]
    norm_num

/-- The mean of the logarithm of the Gaussian tail in the replica-symmetric functional is bounded
when `q` and `(ρ - q)⁻¹` are bounded. -/
private theorem exists_abs_integral_log_tail_le : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {τ C₁ q ρ : ℝ}, 0 ≤ τ →
    0 < C₁ → 0 ≤ q → q < ρ → q ≤ C₁ → (ρ - q)⁻¹ ≤ C₁ →
    |∫ z, Real.log ((gaussianReal 0 1).real (Ici ((τ - √q * z) / √(ρ - q)))) ∂gaussianReal 0 1| ≤
      C₂ * (1 + τ * √C₁ + C₁) ^ 2 * 4 := by
  obtain ⟨C₂, hC₂, hlog⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  refine ⟨C₂, hC₂, fun {τ C₁ q ρ} hτ hC₁0 hq hqρ hqC hdC => ?_⟩
  have hd : 0 < ρ - q := sub_pos.2 hqρ
  set L : ℝ := 1 + τ * √C₁ + C₁ with hL
  have hv (z : ℝ) : 1 + |(τ - √q * z) / √(ρ - q)| ≤ L * (1 + |z|) := by
    have h1 : (√(ρ - q))⁻¹ ≤ √C₁ := by
      rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hdC
    have h2 : |τ - √q * z| ≤ τ + √C₁ * |z| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hτ, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hd), div_eq_mul_inv]
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    have h4 : √C₁ * √C₁ = C₁ := Real.mul_self_sqrt hC₁0.le
    have h5 : (τ + √C₁ * |z|) * √C₁ = τ * √C₁ + C₁ * |z| := by rw [add_mul, mul_right_comm, h4]
    have h6 : 0 ≤ (1 + τ * √C₁) * |z| := by positivity
    rw [hL]
    linarith only [h3, h5, h6, hC₁0, abs_nonneg z]
  obtain ⟨hi, hi4⟩ := integrable_and_integral_one_add_abs_sq_le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (C₂ * L ^ 2)) (ae_of_all _ fun z =>
    ?_)).trans ?_
  · refine (Real.norm_eq_abs _).trans_le ((hlog _).trans ?_)
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hv z) 2) hC₂
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi4 (by positivity)

/-- **The replica-symmetric value of the hard constraints is bounded below** on compact sets of the
parameters with load less than two. -/
theorem exists_neg_le_shcherbinaTirozziHardFunctional (κ₀ κ₁ α₀ h₀ τ : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α κ h q₀ ρ₀ : ℝ), 0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ₀) 0 (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ) 0 ρ₀ →
      -C ≤ shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ hκ₀
    hα₀ hτ
  obtain ⟨C₂, hC₂, hlogI⟩ := exists_abs_integral_log_tail_le
  set L : ℝ := 1 + τ * √C₁ + C₁ with hL
  refine ⟨|2 * (C₂ * L ^ 2 * 4) + C₁ / 2 + |κ₁| * |C₁| + |Real.log (2 * κ₀)| / 2|, abs_nonneg _,
    fun α κ h q ρ hα hα' hκ hκ' hh hq hqρ hcq hcρ => ?_⟩
  obtain ⟨hqC, hρC, hdC⟩ := hC₁ α κ h q ρ hα hα' hκ hκ' hh hq hqρ hcq hcρ
  have hd : 0 < ρ - q := sub_pos.2 hqρ
  have hC₁0 : 0 < C₁ := (inv_pos.2 hd).trans_le hdC
  have hint := hlogI hτ hC₁0 hq hqρ hqC hdC
  rw [shcherbinaTirozziHardFunctional_def]
  set I := ∫ z, Real.log ((gaussianReal 0 1).real (Ici ((τ - √q * z) / √(ρ - q))))
      ∂gaussianReal 0 1
  have h1 : -(2 * (C₂ * L ^ 2 * 4)) ≤ α * I := by
    have h2 := mul_le_mul (hα'.trans hα₀.le) hint (abs_nonneg I) zero_le_two
    rw [← abs_of_nonneg hα, ← abs_mul] at h2
    linarith only [h2, neg_abs_le (α * I)]
  have h2 : 0 ≤ q / (2 * (ρ - q)) := by positivity
  have h3 : -C₁ ≤ Real.log (ρ - q) := by
    have := (Real.log_le_sub_one_of_pos (inv_pos.2 hd)).trans (sub_le_self _ zero_le_one)
    rw [Real.log_inv] at this
    linarith only [this, hdC]
  have h4 : κ * ρ ≤ |κ₁| * |C₁| := mul_le_mul (hκ'.trans (le_abs_self _))
    (hρC.trans (le_abs_self _)) (hq.trans hqρ.le) (abs_nonneg _)
  have h5 : 0 ≤ h ^ 2 * (ρ - q) / 2 := by positivity
  have h6 : Real.log (2 * κ₀) ≤ Real.log (2 * κ) :=
    Real.log_le_log (by positivity) (by linarith only [hκ])
  linarith only [h1, h2, h3, h4, h5, h6, neg_abs_le (Real.log (2 * κ₀)),
    le_abs_self (2 * (C₂ * L ^ 2 * 4) + C₁ / 2 + |κ₁| * |C₁| + |Real.log (2 * κ₀)| / 2)]

end SpinGlasses
