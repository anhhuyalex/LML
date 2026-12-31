/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Gaussian integrals with a different variance along one axis

Let `e` be a unit vector of a finite-dimensional real inner product space `E` and let
`S = (ℝ ∙ e).orthogonalScaling s`. The weight `exp (-(p ‖S z - c‖² + r (‖z‖² - ⟪e, z⟫²)))` has the
precision `p` along `e` and the precision `P = p s² + r` on the orthogonal complement of `e`.

* `mul_sq_norm_transvection_sub_le`: completing the square for this weight;
* `setIntegral_le_of_le_mul_exp_orthogonalScaling`: a set integral dominated by `C`
  times the weight is at most `C √(P / p) (π / P) ^ (d / 2)`, `d = dim E`.
-/

@[expose] public section

open MeasureTheory Module
open scoped InnerProductSpace RealInnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Completing the square for an axis scaling.** Let `S = (ℝ ∙ e).orthogonalScaling s`,
`P = p s² + r`, `τ = √(p / P)`, let `T` fix the orthogonal complement of the unit vector `e` and
multiply `e` by `τ`, and put `c' = (p s / P) • c + (τ - p s / P) ⟪e, c⟫ • e`. Then
`P ‖T z - c'‖² ≤ p ‖S z - c‖² + r (‖z‖² - ⟪e, z⟫²)`. The difference of the two sides is `p r / P`
times the squared distance of `c` to the axis. -/
theorem mul_sq_norm_transvection_sub_le {e : E} (he : ‖e‖ = 1) {s p r : ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (hP : 0 < p * s ^ 2 + r) (c z : E) :
    (p * s ^ 2 + r) * ‖LinearMap.transvection ((√(p / (p * s ^ 2 + r)) - 1) •
          (innerSL ℝ e).toLinearMap) e z - ((p * s / (p * s ^ 2 + r)) • c +
          ((√(p / (p * s ^ 2 + r)) - p * s / (p * s ^ 2 + r)) * ⟪e, c⟫) • e)‖ ^ 2 ≤
      p * ‖(ℝ ∙ e).orthogonalScaling s z - c‖ ^ 2 + r * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = p * s ^ 2 + r := ⟨_, rfl⟩
  rw [← hPdef] at hP ⊢
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(p / P) := ⟨_, rfl⟩
  have hτ2 : P * τ ^ 2 = p := by
    rw [hτ, Real.sq_sqrt (by positivity)]
    field_simp
  have hc : ⟪e, c⟫ ^ 2 ≤ ‖c‖ ^ 2 := sq_inner_le_norm_sq_of_norm_eq_one he c
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  -- both sides as polynomials in the inner products
  have h1 : ‖LinearMap.transvection ((τ - 1) • (innerSL ℝ e).toLinearMap) e z -
      ((p * s / P) • c + ((τ - p * s / P) * ⟪e, c⟫) • e)‖ ^ 2 =
      ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2 + (τ * (⟪e, z⟫ - ⟪e, c⟫)) ^ 2 -
        2 * (p * s / P) * (⟪z, c⟫ - ⟪e, z⟫ * ⟪e, c⟫) +
        (p * s / P) ^ 2 * (‖c‖ ^ 2 - ⟪e, c⟫ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, LinearMap.transvection.apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul, inner_sub_left,
      inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hee, real_inner_comm e z, real_inner_comm e c, real_inner_comm z c]
    ring
  have h2 : ‖(ℝ ∙ e).orthogonalScaling s z - c‖ ^ 2 = s ^ 2 * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) +
      (⟪e, z⟫ - ⟪e, c⟫) ^ 2 - 2 * s * (⟪z, c⟫ - ⟪e, z⟫ * ⟪e, c⟫) +
        (‖c‖ ^ 2 - ⟪e, c⟫ ^ 2) := by
    have h : ⟪(ℝ ∙ e).orthogonalScaling s z, c⟫ = s * ⟪z, c⟫ + (1 - s) * ⟪e, z⟫ * ⟪e, c⟫ := by
      simp [Submodule.orthogonalScaling_singleton_apply he, inner_add_left, inner_smul_left]
    rw [norm_sub_sq_real, Submodule.norm_sq_orthogonalScaling_singleton he, h]
    ring
  have h3 : p * ‖(ℝ ∙ e).orthogonalScaling s z - c‖ ^ 2 + r * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) -
      P * ‖LinearMap.transvection ((τ - 1) • (innerSL ℝ e).toLinearMap) e z -
        ((p * s / P) • c + ((τ - p * s / P) * ⟪e, c⟫) • e)‖ ^ 2 =
      p * r / P * (‖c‖ ^ 2 - ⟪e, c⟫ ^ 2) := by
    rw [h1, h2, mul_pow τ]
    have h4 : P * (τ ^ 2 * (⟪e, z⟫ - ⟪e, c⟫) ^ 2) = p * (⟪e, z⟫ - ⟪e, c⟫) ^ 2 := by
      rw [← mul_assoc, hτ2]
    have hr' : r = P - p * s ^ 2 := by rw [hPdef]; ring
    have h5 : P * (p * s / P) = p * s := by field_simp
    have h6 : p * r / P = p - (p * s) * (p * s / P) := by rw [hr']; field_simp
    rw [h6]
    linear_combination (-1 : ℝ) * h4 + (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) * hr' +
      (2 * (⟪z, c⟫ - ⟪e, z⟫ * ⟪e, c⟫) - p * s / P * (‖c‖ ^ 2 - ⟪e, c⟫ ^ 2)) * h5
  rw [← hτ]
  have h7 : 0 ≤ p * r / P * (‖c‖ ^ 2 - ⟪e, c⟫ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hc)
  linarith

/-- **A set integral dominated by a Gaussian with a different variance along one axis.** Let `e` be
a unit vector, `S = (ℝ ∙ e).orthogonalScaling s`, `p > 0`, `r ≥ 0` and `P = p s² + r > 0`. If
`f z ≤ C exp (-(p ‖S z - c‖² + r (‖z‖² - ⟪e, z⟫²)))` on a measurable set `A`, then
`∫_A f ≤ C √(P / p) (π / P) ^ (d / 2)`, `d = dim E`. -/
theorem setIntegral_le_of_le_mul_exp_orthogonalScaling [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {e : E} (he : ‖e‖ = 1) {s p r C : ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (hP : 0 < p * s ^ 2 + r) (hC : 0 ≤ C) (c : E) {A : Set E}
    (hA : MeasurableSet A) {f : E → ℝ}
    (hf : ∀ z ∈ A, f z ≤ C * Real.exp (-(p * ‖(ℝ ∙ e).orthogonalScaling s z - c‖ ^ 2 +
      r * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2)))) :
    ∫ z in A, f z ≤
      C * √((p * s ^ 2 + r) / p) * (π / (p * s ^ 2 + r)) ^ ((finrank ℝ E : ℝ) / 2) := by
  have hτ : 0 < √(p / (p * s ^ 2 + r)) := Real.sqrt_pos.2 (by positivity)
  have hdet : LinearMap.det (LinearMap.transvection ((√(p / (p * s ^ 2 + r)) - 1) •
      (innerSL ℝ e).toLinearMap) e) = √(p / (p * s ^ 2 + r)) := by
    rw [LinearMap.transvection.det]
    simp [he]
  have h := setIntegral_le_mul_rpow_of_le_mul_exp_neg_mul_sq_norm_linearMap_sub hA hP hC
    (hdet.trans_ne hτ.ne') _ fun z hz => (hf z hz).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by
        have := mul_sq_norm_transvection_sub_le he hp hr hP c z
        rw [neg_mul]
        exact neg_le_neg this)) hC)
  rwa [hdet, abs_of_pos (inv_pos.2 hτ), ← Real.sqrt_inv, inv_div] at h
