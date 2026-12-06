/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables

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

/-- The defining formula of `shcherbinaTirozziRBar`, for rewriting. -/
theorem shcherbinaTirozziRBar_def (u : ℝ → ℝ) (α q c : ℝ) :
    shcherbinaTirozziRBar u α q c =
      α * ∫ z, (∫ ξ, (deriv (deriv u) (Real.sqrt q * z + c * ξ) +
            deriv u (Real.sqrt q * z + c * ξ) ^ 2) *
          Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := rfl

private theorem integral_comp_inv_mul_sqrt_sq_mul_gaussianReal {a : ℝ} (ha : a ≠ 0)
    (q : ℝ) (F : ℝ → ℝ) :
    (∫ z, F ((a⁻¹ * Real.sqrt (a ^ 2 * q)) * z) ∂gaussianReal 0 1) =
      ∫ z, F (Real.sqrt q * z) ∂gaussianReal 0 1 := by
  have h : |a⁻¹ * Real.sqrt (a ^ 2 * q)| = Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
      inv_mul_cancel_left₀ (abs_ne_zero.2 ha)]
  rw [← integral_gaussianReal_abs_mul, h]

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
  simp only [shcherbinaTirozziRBar_def]
  simp_rw [hD₂, hD₁, hx, mul_pow, ← mul_add]
  simp only [mul_assoc, integral_const_mul, mul_div_assoc]
  change α * (a⁻¹ ^ 2 * ∫ z, F (a⁻¹ * (Real.sqrt (a ^ 2 * q) * z)) ∂gaussianReal 0 1) =
    a⁻¹ ^ 2 * (α * ∫ z, F (Real.sqrt q * z) ∂gaussianReal 0 1)
  have hmap := integral_comp_inv_mul_sqrt_sq_mul_gaussianReal ha q F
  simp only [mul_assoc] at hmap
  rw [hmap]
  ring

/-- **Talagrand, Lemma 3.3.10, Eq. (3.144).** The RS parameter `r` averages the squared first
derivative of the smoothed log weight, and `r̄ - r` averages its second derivative. -/
theorem shcherbinaTirozziR_eq_integral_deriv_sq_and_RBar_sub_R
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (α q c : ℝ) :
    let v (y : ℝ) := Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂gaussianReal 0 1)
    shcherbinaTirozziR u α q c = α * ∫ z, deriv v (Real.sqrt q * z) ^ 2 ∂gaussianReal 0 1 ∧
      shcherbinaTirozziRBar u α q c - shcherbinaTirozziR u α q c =
        α * ∫ z, deriv (deriv v) (Real.sqrt q * z) ∂gaussianReal 0 1 := by
  intro v
  let a (z : ℝ) := Real.sqrt q * z
  let G := gaussianReal 0 1
  let Z (y : ℝ) := ∫ ξ, Real.exp (u (y + c * ξ)) ∂G
  let A (y : ℝ) := (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂G) / Z y
  let K (y : ℝ) := (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
    Real.exp (u (y + c * ξ)) ∂G) / Z y
  have h (y : ℝ) := hasDerivAt_log_integral_exp_comp_add_gaussianReal hu hu₂ hu0 hD hD₂ c y
  have hA : deriv v = A := funext fun y => (h y).2.1.deriv
  have hK (y : ℝ) : deriv A y = K y - A y ^ 2 := (h y).2.2.deriv
  have hum := hu.continuous.measurable
  have ha : Measurable a := by fun_prop
  have hi (y : ℝ) := integrable_exp_comp_add_gaussianReal hum hu0 y c
  have hZi := ae_of_all G fun z => hi (a z)
  have hAi : Integrable (fun z => A (a z) ^ 2) G :=
    (memLp_integral_mul_exp_comp_add_div_of_abs_le hum (measurable_deriv u) ha c
      hD hZi 2).integrable_sq
  have hKi : Integrable (fun z => K (a z)) G :=
    (memLp_integral_mul_exp_comp_add_div_of_abs_le hum
      ((measurable_deriv (deriv u)).add ((measurable_deriv u).pow_const 2)) ha c
      (abs_deriv_deriv_add_sq_deriv_le hD hD₂) hZi 1).integrable le_rfl
  constructor
  · rw [hA]
    rfl
  · simp_rw [hA, hK]
    change α * (∫ z, K (a z) ∂G) - α * (∫ z, A (a z) ^ 2 ∂G) =
      α * ∫ z, K (a z) - A (a z) ^ 2 ∂G
    rw [integral_sub hKi hAi, mul_sub]

end SpinGlasses
