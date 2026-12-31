/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian averages of ratios of hyperbolic functions (Talagrand, Lemma 4.6.3)

These identities are model-free. In the book they evaluate the Gaussian endpoint of the cavity
interpolation of the Hopfield model.

Talagrand, *Spin Glasses*, Section 4.6, Lemma 4.6.3, (4.184)–(4.187). At the endpoint `t = 0` of
the interpolation (4.180)–(4.182) the cavity field of the last spin is replaced by the Gaussian
`z √r + ξ √(ρ - r)`, so the Gibbs average over the other spins factors out and the averages over the
last spin are ratios of Gaussian integrals of `sinh` and `cosh`. Write `u = √r`, `v = √(ρ - r)` and
`Y = β u z + c` (the book's `Y = β z √r + β μ + h`). With `S(z) = 𝔼_ξ sinh (Y + β v ξ)` and
`C(z) = 𝔼_ξ cosh (Y + β v ξ)`:

* `integral_div_integral_cosh_eq_tanh`: `𝔼_z S/C = 𝔼 tanh Y` (4.184) and
  `𝔼_z (S/C)² = 𝔼 tanh² Y` (4.185).
* `integral_mul_sinh_div_integral_cosh_eq`: `𝔼_z 𝔼_ξ[(u z + v ξ) sinh (Y + β v ξ)] / C =
  β v² + β u² (1 - 𝔼 tanh² Y)` (4.186).
* `integral_sinh_mul_cosh_div_integral_cosh_sq_eq`:
  `𝔼_z S · 𝔼_ξ[(u z + v ξ) cosh (Y + β v ξ)] / C² = β v² 𝔼 tanh² Y + β u² (1 - 𝔼 tanh² Y)`
  (4.187).
* `integral_id_mul_tanh_affine_gaussianReal`: Stein's lemma `𝔼 [z tanh (b z + c)] =
  b 𝔼 (1 - tanh² (b z + c))`; `integrable_sinh_cosh_affine_gaussianReal`,
  `integrable_id_mul_tanh_and_tanh_sq_gaussianReal`: the integrability facts used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-- Gaussian averages over the auxiliary variable: `𝔼_ξ sinh (y + a ξ) = exp (a²/2) sinh y`,
`𝔼_ξ cosh (y + a ξ) = exp (a²/2) cosh y`, and the ratio is `tanh y`. -/
theorem integral_sinh_div_integral_cosh_add_mul_gaussianReal (a y : ℝ) :
    (∫ ξ, Real.sinh (y + a * ξ) ∂(gaussianReal 0 1)) /
      (∫ ξ, Real.cosh (y + a * ξ) ∂(gaussianReal 0 1)) = Real.tanh y := by
  simp_rw [add_comm y]
  rw [integral_sinh_mul_add_gaussianReal, integral_cosh_mul_add_gaussianReal,
    mul_div_mul_left _ _ (Real.exp_pos _).ne', Real.tanh_eq_sinh_div_cosh]

/-- **Talagrand (4.184)–(4.185).** For `Y = b z + c` and any `a`,
`𝔼_z [𝔼_ξ sinh (Y + a ξ) / 𝔼_ξ cosh (Y + a ξ)] = 𝔼 tanh Y`, and the same with squares. -/
theorem integral_div_integral_cosh_eq_tanh (a b c : ℝ) :
    ∫ z, (∫ ξ, Real.sinh (b * z + c + a * ξ) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.cosh (b * z + c + a * ξ) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) =
      ∫ z, Real.tanh (b * z + c) ∂(gaussianReal 0 1) ∧
    ∫ z, ((∫ ξ, Real.sinh (b * z + c + a * ξ) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.cosh (b * z + c + a * ξ) ∂(gaussianReal 0 1))) ^ 2 ∂(gaussianReal 0 1) =
      ∫ z, Real.tanh (b * z + c) ^ 2 ∂(gaussianReal 0 1) := by
  simp only [integral_sinh_div_integral_cosh_add_mul_gaussianReal, and_self]

/-- Stein's lemma for `tanh`: `𝔼 [z tanh (b z + c)] = b 𝔼 (1 - tanh² (b z + c))`. -/
theorem integral_id_mul_tanh_affine_gaussianReal (b c : ℝ) :
    ∫ z, z * Real.tanh (b * z + c) ∂(gaussianReal 0 1) =
      b * ∫ z, (1 - Real.tanh (b * z + c) ^ 2) ∂(gaussianReal 0 1) := by
  have h := integral_deriv_comp_affine_mul_id_gaussianReal_of_bounded
    (f' := Real.tanh) (f'' := fun y => 1 - Real.tanh y ^ 2) (C₂ := 1)
    Real.hasDerivAt_tanh_one_sub_sq
    (fun y => by
      have h0 := sq_nonneg (Real.tanh y)
      have h1 : Real.tanh y ^ 2 ≤ 1 := by
        have := Real.abs_tanh_lt_one y
        nlinarith [abs_nonneg (Real.tanh y), sq_abs (Real.tanh y)]
      rw [abs_le]; constructor <;> linarith) c b
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

/-- `z tanh (b z + c)` and `tanh² (b z + c)` are integrable for a standard Gaussian `z`. -/
theorem integrable_id_mul_tanh_and_tanh_sq_gaussianReal (b c : ℝ) :
    Integrable (fun z : ℝ => z * Real.tanh (b * z + c)) (gaussianReal 0 1) ∧
    Integrable (fun z : ℝ => Real.tanh (b * z + c) ^ 2) (gaussianReal 0 1) := by
  refine ⟨((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl |>.norm).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_), (integrable_const 1).mono' (by fun_prop)
    (ae_of_all _ fun z => ?_)⟩
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, id]
    exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_tanh_lt_one _).le
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := Real.abs_tanh_lt_one (b * z + c)
    nlinarith [abs_nonneg (Real.tanh (b * z + c)), sq_abs (Real.tanh (b * z + c))]

/-- `sinh (a ξ + y)`, `cosh (a ξ + y)` and their products with `ξ` are integrable for a standard
Gaussian `ξ`. -/
theorem integrable_sinh_cosh_affine_gaussianReal (a y : ℝ) :
    Integrable (fun ξ : ℝ => Real.sinh (a * ξ + y)) (gaussianReal 0 1) ∧
    Integrable (fun ξ : ℝ => Real.cosh (a * ξ + y)) (gaussianReal 0 1) ∧
    Integrable (fun ξ : ℝ => ξ * Real.sinh (a * ξ + y)) (gaussianReal 0 1) ∧
    Integrable (fun ξ : ℝ => ξ * Real.cosh (a * ξ + y)) (gaussianReal 0 1) := by
  have hp := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a
  have hm := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-a)
  have hp' := integrable_id_mul_exp_mul_gaussianReal a
  have hm' := integrable_id_mul_exp_mul_gaussianReal (-a)
  have ec : ∀ ξ : ℝ, Real.cosh (a * ξ + y) =
      (Real.exp y * Real.exp (a * ξ) + Real.exp (-y) * Real.exp (-a * ξ)) / 2 := fun ξ => by
    rw [Real.cosh_eq, Real.exp_add, show -(a * ξ + y) = -y + -a * ξ by ring, Real.exp_add]
    ring
  have es : ∀ ξ : ℝ, Real.sinh (a * ξ + y) =
      (Real.exp y * Real.exp (a * ξ) - Real.exp (-y) * Real.exp (-a * ξ)) / 2 := fun ξ => by
    rw [Real.sinh_add_eq_exp, neg_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [es]; exact ((hp.const_mul _).sub (hm.const_mul _)).div_const 2
  · simp_rw [ec]; exact ((hp.const_mul _).add (hm.const_mul _)).div_const 2
  · simp_rw [es, mul_div_assoc', mul_sub, mul_left_comm _ (Real.exp _)]
    exact ((hp'.const_mul _).sub (hm'.const_mul _)).div_const 2
  · simp_rw [ec, mul_div_assoc', mul_add, mul_left_comm _ (Real.exp _)]
    exact ((hp'.const_mul _).add (hm'.const_mul _)).div_const 2

/-- **Talagrand (4.186).** For `Y = β u z + c`:
`𝔼_z [𝔼_ξ ((u z + v ξ) sinh (Y + β v ξ)) / 𝔼_ξ cosh (Y + β v ξ)] = β v² + β u² (1 - 𝔼 tanh² Y)`. -/
theorem integral_mul_sinh_div_integral_cosh_eq (β u v c : ℝ) :
    ∫ z, (∫ ξ, (u * z + v * ξ) * Real.sinh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.cosh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) =
      β * v ^ 2 + β * u ^ 2 *
        (1 - ∫ z, Real.tanh (β * u * z + c) ^ 2 ∂(gaussianReal 0 1)) := by
  have hpt : ∀ z : ℝ, (∫ ξ, (u * z + v * ξ) * Real.sinh (β * u * z + c + β * v * ξ)
      ∂(gaussianReal 0 1)) / (∫ ξ, Real.cosh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) =
      β * v ^ 2 + u * (z * Real.tanh (β * u * z + c)) := fun z => by
    set y := β * u * z + c
    have hS := (integral_id_mul_sinh_cosh_mul_add_gaussianReal (β * v) y).1
    obtain ⟨hs, -, hξ, -⟩ := integrable_sinh_cosh_affine_gaussianReal (β * v) y
    have e : ∀ ξ : ℝ, (u * z + v * ξ) * Real.sinh (y + β * v * ξ) =
        u * z * Real.sinh (β * v * ξ + y) + v * (ξ * Real.sinh (β * v * ξ + y)) := fun ξ => by
      rw [add_comm y]; ring
    simp_rw [e, add_comm y (β * v * _)]
    rw [integral_add (hs.const_mul _) (hξ.const_mul _), integral_const_mul, integral_const_mul,
      integral_sinh_mul_add_gaussianReal, hS, integral_cosh_mul_add_gaussianReal,
      Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  simp_rw [hpt]
  obtain ⟨hint, hsq⟩ := integrable_id_mul_tanh_and_tanh_sq_gaussianReal (β * u) c
  rw [integral_add (integrable_const _) (hint.const_mul u), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_id_mul_tanh_affine_gaussianReal,
    integral_sub (integrable_const 1) hsq, integral_const, probReal_univ, one_smul]
  ring

/-- **Talagrand (4.187).** For `Y = β u z + c`:
`𝔼_z [𝔼_ξ sinh (Y + β v ξ) · 𝔼_ξ ((u z + v ξ) cosh (Y + β v ξ)) / (𝔼_ξ cosh (Y + β v ξ))²]
= β v² 𝔼 tanh² Y + β u² (1 - 𝔼 tanh² Y)`. -/
theorem integral_sinh_mul_cosh_div_integral_cosh_sq_eq (β u v c : ℝ) :
    ∫ z, (∫ ξ, Real.sinh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) *
        (∫ ξ, (u * z + v * ξ) * Real.cosh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.cosh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) ^ 2
        ∂(gaussianReal 0 1) =
      β * v ^ 2 * ∫ z, Real.tanh (β * u * z + c) ^ 2 ∂(gaussianReal 0 1) + β * u ^ 2 *
        (1 - ∫ z, Real.tanh (β * u * z + c) ^ 2 ∂(gaussianReal 0 1)) := by
  have hpt : ∀ z : ℝ, (∫ ξ, Real.sinh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) *
      (∫ ξ, (u * z + v * ξ) * Real.cosh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) /
      (∫ ξ, Real.cosh (β * u * z + c + β * v * ξ) ∂(gaussianReal 0 1)) ^ 2 =
      β * v ^ 2 * Real.tanh (β * u * z + c) ^ 2 + u * (z * Real.tanh (β * u * z + c)) :=
    fun z => by
    set y := β * u * z + c
    obtain ⟨-, hc, -, hξ⟩ := integrable_sinh_cosh_affine_gaussianReal (β * v) y
    have hC := (integral_id_mul_sinh_cosh_mul_add_gaussianReal (β * v) y).2
    have e : ∀ ξ : ℝ, (u * z + v * ξ) * Real.cosh (y + β * v * ξ) =
        u * z * Real.cosh (β * v * ξ + y) + v * (ξ * Real.cosh (β * v * ξ + y)) := fun ξ => by
      rw [add_comm y]; ring
    simp_rw [e, add_comm y (β * v * _)]
    rw [integral_add (hc.const_mul _) (hξ.const_mul _), integral_const_mul, integral_const_mul,
      integral_sinh_mul_add_gaussianReal, hC, integral_cosh_mul_add_gaussianReal,
      Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  simp_rw [hpt]
  obtain ⟨hint, hsq⟩ := integrable_id_mul_tanh_and_tanh_sq_gaussianReal (β * u) c
  rw [integral_add (hsq.const_mul _) (hint.const_mul u), integral_const_mul, integral_const_mul,
    integral_id_mul_tanh_affine_gaussianReal, integral_sub (integrable_const 1) hsq,
    integral_const, probReal_univ, one_smul]
  ring

end ProbabilityTheory
