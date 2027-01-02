/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalThresholdLaw

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintStability
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness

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
  -- the lower bound at every pair `(q, ρ)`, for the law `α δ_τ` of the threshold
  obtain ⟨c, b, C, hc, hb, hC, H⟩ := exists_forall_le_thresholdLawHardFunctional hα₀
  set B := b * (2 * max τ 0 ^ 2)
  have hB : 0 ≤ B := by positivity
  refine ⟨|B * C₁ + C₁ / 2 + |κ₁| * |C₁| + C + |Real.log (2 * κ₀)| / 2|, abs_nonneg _,
    fun α κ h q ρ hα hα' hκ hκ' hh hq hqρ hcq hcρ => ?_⟩
  obtain ⟨-, hρC, hdC⟩ := hC₁ α κ h q ρ hα hα' hκ hκ' hh hq hqρ hcq hcρ
  have hd : 0 < ρ - q := sub_pos.2 hqρ
  have hfin : IsFiniteMeasure (ENNReal.ofReal α • Measure.dirac τ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h1 := H (2 * max τ 0 ^ 2) (ENNReal.ofReal α • Measure.dirac τ)
    (by simpa [measureReal_def, hα] using hα')
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) (by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hα, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hα'.trans hα₀.le) (sq_nonneg _)) κ κ₁ h q ρ hκ' hq hqρ
  rw [thresholdLawHardFunctional_smul_dirac hα, sub_div] at h1
  have h2 : 0 ≤ c * ρ / (ρ - q) := div_nonneg (mul_nonneg hc.le (hq.trans hqρ.le)) hd.le
  have h3 : -C₁ ≤ Real.log (ρ - q) := by
    have := (Real.log_le_sub_one_of_pos (inv_pos.2 hd)).trans (sub_le_self _ zero_le_one)
    rw [Real.log_inv] at this
    linarith only [this, hdC]
  have h4 : κ₁ * ρ ≤ |κ₁| * |C₁| := mul_le_mul (le_abs_self _)
    (hρC.trans (le_abs_self _)) (hq.trans hqρ.le) (abs_nonneg _)
  have h5 : B / (ρ - q) ≤ B * C₁ := mul_le_mul_of_nonneg_left hdC hB
  have h6 : Real.log (2 * κ₀) ≤ Real.log (2 * κ) :=
    Real.log_le_log (by positivity) (by linarith only [hκ])
  linarith only [h1, h2, h3, h4, h5, h6, neg_abs_le (Real.log (2 * κ₀)),
    le_abs_self (B * C₁ + C₁ / 2 + |κ₁| * |C₁| + C + |Real.log (2 * κ₀)| / 2)]

end SpinGlasses
