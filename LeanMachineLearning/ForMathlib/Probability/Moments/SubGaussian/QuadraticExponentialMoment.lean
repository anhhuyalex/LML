/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.Convex

/-!
# Sub-Gaussian variables from quadratic exponential moments

Let `X` be a centred variable on a probability space with `E exp (X² / K) ≤ A`. Then `X` is
sub-Gaussian with variance proxy `K (1 / 2 + 2 log A)`. For small `t` this follows from
`exp x ≤ x + exp (x²)`, and for large `t` from Young's inequality `t x ≤ t² K / 4 + x² / K`.

## Main results

* `Real.exp_le_add_exp_sq`: `exp x ≤ x + exp (x²)`.
* `ProbabilityTheory.hasSubgaussianMGF_of_integral_exp_sq_div_le`: the sub-Gaussian bound.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.1 (e).
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018), Section 2.5.
-/

open MeasureTheory Real

public section

/-- The function `exp` is at most `x + exp (x²)`. -/
theorem Real.exp_le_add_exp_sq (x : ℝ) : exp x ≤ x + exp (x ^ 2) := by
  have h := add_one_le_exp (x ^ 2)
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [le_of_abs_le (abs_exp_sub_one_sub_id_le hx)]
  rcases lt_abs.1 hx with hx | hx
  · have := exp_le_exp.2 (le_self_pow₀ hx.le two_ne_zero)
    linarith
  · have := exp_le_one_iff.2 (by linarith : x ≤ 0)
    nlinarith

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- Young's inequality for `exp (t x)`. -/
private theorem exp_mul_le_exp_mul_exp_sq_div {K : ℝ} (hK : 0 < K) (t x : ℝ) :
    exp (t * x) ≤ exp (t ^ 2 * K / 4) * exp (x ^ 2 / K) := by
  have h : t ^ 2 * K / 4 + x ^ 2 / K - t * x = (t * K / 2 - x) ^ 2 / K := by
    field_simp
    ring
  rw [← exp_add, exp_le_exp]
  linarith [div_nonneg (sq_nonneg (t * K / 2 - x)) hK.le]

/-- Small powers of a quadratic exponential moment, by the convexity of the cumulant function. -/
private theorem integral_exp_mul_sq_le {K A t : ℝ} (hK : 0 < K) (ht : t ^ 2 * K ≤ 1)
    (hXm : AEStronglyMeasurable X μ) (hint : Integrable (fun ω ↦ exp (X ω ^ 2 / K)) μ)
    (hA : ∫ ω, exp (X ω ^ 2 / K) ∂μ ≤ A) :
    Integrable (fun ω ↦ exp (t ^ 2 * X ω ^ 2)) μ ∧
      ∫ ω, exp (t ^ 2 * X ω ^ 2) ∂μ ≤ exp (t ^ 2 * K * log A) := by
  have hsq (s : ℝ) (hsK : s ≤ K⁻¹) : s ∈ integrableExpSet (fun ω ↦ X ω ^ 2) μ :=
    hint.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le, div_eq_inv_mul]
      gcongr)
  have ht1 : t ^ 2 ≤ K⁻¹ := by rwa [← one_div, le_div_iff₀ hK]
  refine ⟨hsq _ ht1, ?_⟩
  have h := TauCeti.convexOn_cgf.2 (hsq 0 (by positivity)) (hsq K⁻¹ le_rfl)
    (sub_nonneg.2 ht) (by positivity : 0 ≤ t ^ 2 * K) (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, cgf_zero, mul_inv_cancel_right₀ hK.ne'] at h
  rw [← mgf, ← exp_cgf (hsq _ ht1), exp_le_exp]
  refine h.trans (mul_le_mul_of_nonneg_left
    (log_le_log (mgf_pos (hsq _ le_rfl)) ?_) (by positivity))
  simpa only [mgf, div_eq_inv_mul] using hA

/-- **Quadratic exponential moments imply the sub-Gaussian bound:** if `X` is centred and
`E exp (X² / K) ≤ A`, then `X` is sub-Gaussian with variance proxy `K (1 / 2 + 2 log A)`. -/
theorem hasSubgaussianMGF_of_integral_exp_sq_div_le (hXm : AEStronglyMeasurable X μ)
    (hX0 : ∫ ω, X ω ∂μ = 0) {K A : ℝ} (hK : 0 < K)
    (hint : Integrable (fun ω ↦ exp (X ω ^ 2 / K)) μ) (hA : ∫ ω, exp (X ω ^ 2 / K) ∂μ ≤ A) :
    HasSubgaussianMGF X (K * (1 / 2 + 2 * log A)).toNNReal μ := by
  have hA1 : 1 ≤ A := by
    refine le_trans ?_ hA
    calc (1 : ℝ) = ∫ _, 1 ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint fun ω ↦ one_le_exp (by positivity)
  have hL : 0 ≤ log A := log_nonneg hA1
  have hi (t : ℝ) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    (hint.const_mul _).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_mul_le_exp_mul_exp_sq_div hK t _)
  refine ⟨hi, fun t ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases le_or_gt (t ^ 2 * K) 1 with ht | ht
  · -- For small `t`, use `exp x ≤ x + exp (x²)`.
    obtain ⟨hsq, hle⟩ := integral_exp_mul_sq_le hK ht hXm hint hA
    have hX1 : Integrable X μ := by
      refine ((hi 1).add (hi (-1))).mono' hXm (ae_of_all _ fun ω ↦ ?_)
      have h1 := add_one_le_exp (1 * X ω)
      have h2 := add_one_le_exp (-1 * X ω)
      have h3 := exp_pos (1 * X ω)
      have h4 := exp_pos (-1 * X ω)
      exact abs_le.2 ⟨by simp only [Pi.add_apply]; linarith, by simp only [Pi.add_apply]; linarith⟩
    calc mgf X μ t ≤ ∫ ω, (t * X ω + exp (t ^ 2 * X ω ^ 2)) ∂μ := by
          refine integral_mono (hi t) ((hX1.const_mul t).add hsq) fun ω ↦ ?_
          simpa only [mul_pow] using exp_le_add_exp_sq (t * X ω)
      _ = ∫ ω, exp (t ^ 2 * X ω ^ 2) ∂μ := by
          rw [integral_add (hX1.const_mul t) hsq, integral_const_mul, hX0]
          rw [mul_zero, zero_add]
      _ ≤ _ := hle.trans (exp_le_exp.2 (by nlinarith [mul_nonneg hK.le (sq_nonneg t)]))
  · calc mgf X μ t ≤ ∫ ω, exp (t ^ 2 * K / 4) * exp (X ω ^ 2 / K) ∂μ :=
          integral_mono (hi t) (hint.const_mul _)
            fun ω ↦ exp_mul_le_exp_mul_exp_sq_div hK t _
      _ ≤ exp (t ^ 2 * K / 4) * exp (log A) := by
          rw [integral_const_mul, exp_log (by positivity)]
          gcongr
      _ ≤ _ := by
          rw [← exp_add, exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_right ht.le hL]

end ProbabilityTheory
