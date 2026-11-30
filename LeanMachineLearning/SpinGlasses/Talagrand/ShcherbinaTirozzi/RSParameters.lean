/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothing
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# The Shcherbina--Tirozzi model: the replica-symmetric parameters (3.69)

Talagrand, *Spin Glasses*, Vol. I, Eq. (3.69): for a potential `u`, a load `α`, an overlap `q`
and a smoothing scale `c` (the book takes `c = √(ρ - q)`), the parameters `r` and `r̄` are
Gaussian averages of the first two tilted moments of the derivatives of `u`. They appear in
most statements about the replica-symmetric equations, so they are named here.

## Main declarations

* `SpinGlasses.shcherbinaTirozziR`: `r = α 𝔼 V(z √q)²`, `V = 𝔼[u' e^u] / 𝔼 e^u`.
* `SpinGlasses.shcherbinaTirozziRBar`: `r̄ = α 𝔼 W(z √q)`, `W = 𝔼[(u'' + u'²) e^u] / 𝔼 e^u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The parameter `r` of (3.69), at smoothing scale `c`. -/
noncomputable def shcherbinaTirozziR (u : ℝ → ℝ) (α q c : ℝ) : ℝ :=
  α * ∫ z, ((∫ ξ, deriv u (Real.sqrt q * z + c * ξ) *
        Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) /
      ∫ ξ, Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) ^ 2 ∂(gaussianReal 0 1)

/-- The parameter `r̄` of (3.69), at smoothing scale `c`. -/
noncomputable def shcherbinaTirozziRBar (u : ℝ → ℝ) (α q c : ℝ) : ℝ :=
  α * ∫ z, (∫ ξ, (deriv (deriv u) (Real.sqrt q * z + c * ξ) +
          deriv u (Real.sqrt q * z + c * ξ) ^ 2) *
        Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) /
      (∫ ξ, Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)

/-- Scaling the smoothing variables by a positive factor divides the first RS parameter
by the square of that factor. -/
theorem shcherbinaTirozziR_comp_inv_mul (u : ℝ → ℝ) (α q σ : ℝ) {a : ℝ} (ha : 0 < a) :
    shcherbinaTirozziR (fun y => u (a⁻¹ * y)) α (a ^ 2 * q) (a * σ) =
      a⁻¹ ^ 2 * shcherbinaTirozziR u α q σ := by
  have hq : Real.sqrt (a ^ 2 * q) = a * Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hx (z ξ : ℝ) :
      a⁻¹ * (Real.sqrt (a ^ 2 * q) * z + a * σ * ξ) = Real.sqrt q * z + σ * ξ := by
    rw [hq]
    field_simp
  simp only [shcherbinaTirozziR, deriv_comp_mul_left, smul_eq_mul, hx]
  simp only [div_eq_mul_inv, mul_pow, mul_assoc, integral_const_mul]
  ring

/-- The second RS parameter has the same scaling law as the first. -/
theorem shcherbinaTirozziRBar_comp_inv_mul (u : ℝ → ℝ) (α q σ : ℝ) {a : ℝ} (ha : 0 < a) :
    shcherbinaTirozziRBar (fun y => u (a⁻¹ * y)) α (a ^ 2 * q) (a * σ) =
      a⁻¹ ^ 2 * shcherbinaTirozziRBar u α q σ := by
  have hq : Real.sqrt (a ^ 2 * q) = a * Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hx (z ξ : ℝ) :
      a⁻¹ * (Real.sqrt (a ^ 2 * q) * z + a * σ * ξ) = Real.sqrt q * z + σ * ξ := by
    rw [hq]
    field_simp
  have hD₁ : deriv (fun y => u (a⁻¹ * y)) = fun y => a⁻¹ * deriv u (a⁻¹ * y) := by
    funext y
    rw [deriv_comp_mul_left, smul_eq_mul]
  have hD₂ (y : ℝ) :
      deriv (deriv (fun y => u (a⁻¹ * y))) y = a⁻¹ ^ 2 * deriv (deriv u) (a⁻¹ * y) := by
    rw [hD₁, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    ring
  unfold shcherbinaTirozziRBar
  simp_rw [hD₂, hD₁, hx, mul_pow, ← mul_add]
  simp only [div_eq_mul_inv, mul_assoc, integral_const_mul]
  ring

end SpinGlasses
