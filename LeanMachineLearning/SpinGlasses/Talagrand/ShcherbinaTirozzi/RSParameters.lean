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

private theorem integral_comp_inv_mul_sqrt_sq_mul_gaussianReal {a : ℝ} (ha : a ≠ 0)
    (q : ℝ) (F : ℝ → ℝ) :
    (∫ z, F ((a⁻¹ * Real.sqrt (a ^ 2 * q)) * z) ∂gaussianReal 0 1) =
      ∫ z, F (Real.sqrt q * z) ∂gaussianReal 0 1 := by
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, ← mul_assoc]
  rcases lt_or_gt_of_ne ha with ha₀ | ha₀
  · rw [abs_of_neg ha₀, mul_neg, inv_mul_cancel₀ ha, neg_one_mul]
    have hneg : (gaussianReal 0 1).map (MeasurableEquiv.neg ℝ) = gaussianReal 0 1 := by
      change (gaussianReal 0 1).map (fun x => -x) = _
      rw [gaussianReal_map_neg, neg_zero]
    conv_rhs => rw [← hneg, integral_map_equiv]
    simp only [MeasurableEquiv.neg_apply, neg_mul, mul_neg]
  · rw [abs_of_pos ha₀, inv_mul_cancel₀ ha, one_mul]

private theorem inv_mul_sqrt_sq_mul_add {a : ℝ} (ha : a ≠ 0)
    (q σ z ξ : ℝ) : a⁻¹ * (Real.sqrt (a ^ 2 * q) * z + a * σ * ξ) =
      (a⁻¹ * Real.sqrt (a ^ 2 * q)) * z + σ * ξ := by
  rw [mul_add, ← mul_assoc, ← mul_assoc a⁻¹ (a * σ), ← mul_assoc a⁻¹ a σ,
    inv_mul_cancel₀ ha, one_mul]

/-- Scaling the smoothing variables by a nonzero factor divides the first RS parameter
by the square of that factor. -/
theorem shcherbinaTirozziR_comp_inv_mul (u : ℝ → ℝ) (α q σ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    shcherbinaTirozziR (fun y => u (a⁻¹ * y)) α (a ^ 2 * q) (a * σ) =
      a⁻¹ ^ 2 * shcherbinaTirozziR u α q σ := by
  let F (x : ℝ) := ((∫ ξ, deriv u (x + σ * ξ) * Real.exp (u (x + σ * ξ))
        ∂gaussianReal 0 1) / ∫ ξ, Real.exp (u (x + σ * ξ)) ∂gaussianReal 0 1) ^ 2
  have hx := inv_mul_sqrt_sq_mul_add ha q σ
  simp_rw [shcherbinaTirozziR, deriv_comp_mul_left, smul_eq_mul, hx]
  simp only [mul_assoc, integral_const_mul, mul_div_assoc, mul_pow]
  change α * (a⁻¹ ^ 2 * ∫ z, F (a⁻¹ * (Real.sqrt (a ^ 2 * q) * z)) ∂gaussianReal 0 1) =
    a⁻¹ ^ 2 * (α * ∫ z, F (Real.sqrt q * z) ∂gaussianReal 0 1)
  have hmap := integral_comp_inv_mul_sqrt_sq_mul_gaussianReal ha q F
  simp only [mul_assoc] at hmap
  rw [hmap]
  ring

/-- The second RS parameter has the same scaling law as the first. -/
theorem shcherbinaTirozziRBar_comp_inv_mul (u : ℝ → ℝ) (α q σ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    shcherbinaTirozziRBar (fun y => u (a⁻¹ * y)) α (a ^ 2 * q) (a * σ) =
      a⁻¹ ^ 2 * shcherbinaTirozziRBar u α q σ := by
  let F (x : ℝ) := (∫ ξ, (deriv (deriv u) (x + σ * ξ) + deriv u (x + σ * ξ) ^ 2) *
      Real.exp (u (x + σ * ξ)) ∂gaussianReal 0 1) /
      (∫ ξ, Real.exp (u (x + σ * ξ)) ∂gaussianReal 0 1)
  have hx := inv_mul_sqrt_sq_mul_add ha q σ
  have hD₁ : deriv (fun y => u (a⁻¹ * y)) = fun y => a⁻¹ * deriv u (a⁻¹ * y) := by
    funext y
    rw [deriv_comp_mul_left, smul_eq_mul]
  have hD₂ (y : ℝ) :
      deriv (deriv (fun y => u (a⁻¹ * y))) y = a⁻¹ ^ 2 * deriv (deriv u) (a⁻¹ * y) := by
    rw [hD₁, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    ring
  unfold shcherbinaTirozziRBar
  simp_rw [hD₂, hD₁, hx, mul_pow, ← mul_add]
  simp only [mul_assoc, integral_const_mul, mul_div_assoc]
  change α * (a⁻¹ ^ 2 * ∫ z, F (a⁻¹ * (Real.sqrt (a ^ 2 * q) * z)) ∂gaussianReal 0 1) =
    a⁻¹ ^ 2 * (α * ∫ z, F (Real.sqrt q * z) ∂gaussianReal 0 1)
  have hmap := integral_comp_inv_mul_sqrt_sq_mul_gaussianReal ha q F
  simp only [mul_assoc] at hmap
  rw [hmap]
  ring

end SpinGlasses
