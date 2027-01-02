/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.SoftThresholdMean
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean

/-!
# The replica-symmetric equations of the cube perceptron at small density

Let `1_[τ, ∞) ≤ w ≤ 1` be a measurable weight, and `θ = z √q + ξ √(1 - q)` with `z`, `ξ`
independent standard Gaussian variables. The equations are

`q = 𝔼 tanh² (z √r)`, `r = α / (1 - q) · 𝔼 (𝔼_ξ ξ w(θ) / 𝔼_ξ w(θ))²`.

For `w = exp u` these are (9.65) of Talagrand, *Mean Field Models for Spin Glasses*, Volume II. The
quotient is at most the inverse Mills ratio, so the equations have a solution for `α` small, with a
constant that does not depend on `w`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {w : ℝ → ℝ} {τ q : ℝ}

/-- The mean of the squared quotient of the equations is at most `L (1 + τ²)` for `q ≤ 1 / 2`, and
it is continuous in `q` there. The constant `L` does not depend on the weight. -/
private theorem exists_integral_sq_quotient_le_and_continuousOn :
    ∃ L : ℝ, 0 < L ∧ ∀ (τ : ℝ) (w : ℝ → ℝ), Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
      (∀ x, τ ≤ x → w x = 1) →
      ContinuousOn (fun q => ∫ z, ((∫ g, g * w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) /
        ∫ g, w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1) (Icc 0 (1 / 2)) ∧
      ∀ q ∈ Icc (0 : ℝ) (1 / 2),
        ∫ z, ((∫ g, g * w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) /
          ∫ g, w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 ≤
          L * (1 + τ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le_max_add
  refine ⟨12 + 2 * C ^ 2, by positivity, fun τ w hw hw0 hw1 hwτ => ?_⟩
  have hb (q) (hq : q ∈ Icc (0 : ℝ) (1 / 2)) : 0 < √(1 - q) := Real.sqrt_pos.2 (by linarith [hq.2])
  have hbound (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (1 / 2)) (z : ℝ) :
      ((∫ g, g * w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) /
        ∫ g, w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) ^ 2 ≤
        8 * τ ^ 2 + 2 * C ^ 2 + 4 * z ^ 2 := by
    have h := (abs_integral_id_mul_comp_add_mul_div_le_mills (a := √q * z) hw hw0 hw1 hwτ
      (hb q hq)).trans (hC _)
    have hY : max ((τ - √q * z) / √(1 - q)) 0 ^ 2 ≤ 4 * τ ^ 2 + 2 * z ^ 2 := by
      have h1 : max ((τ - √q * z) / √(1 - q)) 0 ^ 2 ≤ (τ - √q * z) ^ 2 / (1 - q) := by
        rw [← Real.sq_sqrt (Real.sqrt_pos.1 (hb q hq)).le, ← div_pow,
          Real.sq_sqrt (Real.sqrt_pos.1 (hb q hq)).le]
        refine sq_le_sq.2 ?_
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
      refine h1.trans ((div_le_iff₀ (by linarith [hq.2])).2 ?_)
      have h2 : (τ - √q * z) ^ 2 ≤ 2 * τ ^ 2 + 2 * q * z ^ 2 := by
        nlinarith [sq_nonneg (τ + √q * z), Real.sq_sqrt hq.1]
      nlinarith [mul_le_mul_of_nonneg_right hq.2 (sq_nonneg z),
        mul_le_mul_of_nonneg_left hq.2 (sq_nonneg τ)]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h3
    nlinarith [sq_nonneg (max ((τ - √q * z) / √(1 - q)) 0 - C)]
  have h4 : Integrable (fun z : ℝ => 4 * z ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal
      2).integrable_sq.const_mul 4
  have hdom : Integrable (fun z : ℝ => 8 * τ ^ 2 + 2 * C ^ 2 + 4 * z ^ 2) (gaussianReal 0 1) :=
    (integrable_const _).add h4
  have hmeas (q : ℝ) : Measurable fun z => (∫ g, g * w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) /
      ∫ g, w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1 := by
    have h1 : Measurable fun p : ℝ × ℝ => p.2 * w (√q * p.1 + √(1 - q) * p.2) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => w (√q * p.1 + √(1 - q) * p.2) := by fun_prop
    exact h1.stronglyMeasurable.integral_prod_right'.measurable.div
      h2.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨continuousOn_of_dominated (fun q _ => (hmeas q).pow_const 2 |>.aestronglyMeasurable)
    (fun q hq => .of_forall fun z => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hbound q hq z))
    hdom (.of_forall fun z q₀ hq₀ => ?_), fun q hq => ?_⟩
  · have hu : Tendsto (fun q => √q * z) (𝓝[Icc 0 (1 / 2)] q₀) (𝓝 (√q₀ * z)) :=
      (Continuous.tendsto (by fun_prop) q₀).mono_left nhdsWithin_le_nhds
    have hv : Tendsto (fun q => √(1 - q)) (𝓝[Icc 0 (1 / 2)] q₀) (𝓝 √(1 - q₀)) :=
      (Continuous.tendsto (by fun_prop) q₀).mono_left nhdsWithin_le_nhds
    have hw' (x : ℝ) : |w x| ≤ 1 := (abs_of_nonneg (hw0 x)).trans_le (hw1 x)
    exact ((tendsto_integral_id_mul_comp_add_mul_gaussianReal hu hv (hb q₀ hq₀).ne' hw hw').div
      (tendsto_integral_comp_add_mul_gaussianReal hu hv (hb q₀ hq₀).ne' hw hw')
      (integral_comp_add_mul_gaussianReal_pos_of_eq_one hw hw0 hw1 hwτ (hb q₀ hq₀)).ne').pow 2
  · refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) hdom
      (.of_forall (hbound q hq))).trans ?_
    rw [integral_add (integrable_const _) h4, integral_const_mul, integral_sq_gaussianReal_zero_one]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg τ, mul_nonneg (sq_nonneg C) (sq_nonneg τ)]

/-- **The replica-symmetric equations of the cube perceptron have a solution at small density**
(Talagrand, Volume II, Theorem 9.5.1, existence in (9.65)). The weight is only measurable with
`1_[τ, ∞) ≤ w ≤ 1`, and the constant `L` does not depend on it. The book asks for `w = exp u` with
`u` smooth. -/
theorem exists_soft_halfspace_fixed_point :
    ∃ L : ℝ, 0 < L ∧ ∀ (τ α : ℝ) (w : ℝ → ℝ), Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
      (∀ x, τ ≤ x → w x = 1) → 0 ≤ α → L * (1 + τ ^ 2) * α ≤ 1 →
      ∃ q ∈ Icc (0 : ℝ) (1 / 2), ∃ r, 0 ≤ r ∧
        q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
        r = α * ((∫ z, ((∫ g, g * w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) /
          ∫ g, w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1) / (1 - q)) := by
  obtain ⟨L, hL, h⟩ := exists_integral_sq_quotient_le_and_continuousOn
  refine ⟨4 * L, by positivity, fun τ α w hw hw0 hw1 hwτ hα hsmall => ?_⟩
  obtain ⟨hcont, hle⟩ := h τ w hw hw0 hw1 hwτ
  set V : ℝ → ℝ := fun q => ∫ z, ((∫ g, g * w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) /
    ∫ g, w (√q * z + √(1 - q) * g) ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 with hV
  set r : ℝ → ℝ := fun q => α * (V q / (1 - q)) with hr
  have hr0 (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ r q :=
    mul_nonneg hα (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by linarith [hq.2]))
  have hr_le (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (1 / 2)) : r q ≤ 1 / 2 := by
    have h1 : V q / (1 - q) ≤ 2 * (L * (1 + τ ^ 2)) :=
      (div_le_iff₀ (by linarith [hq.2])).2 ((hle q hq).trans (by
        nlinarith [hq.2, mul_nonneg hL.le (add_nonneg zero_le_one (sq_nonneg τ))]))
    exact (mul_le_mul_of_nonneg_left h1 hα).trans (by linarith)
  have hψ : ContinuousOn (fun q => ∫ z, Real.tanh (z * √(r q)) ^ 2 ∂gaussianReal 0 1)
      (Icc 0 (1 / 2)) :=
    lipschitzWith_one_integral_tanh_sq_sqrt.continuous.comp_continuousOn
      ((hcont.div (continuousOn_const.sub continuousOn_id) fun q hq =>
        (show (0 : ℝ) < 1 - q by linarith [hq.2]).ne').const_smul α)
  obtain ⟨q, hq, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hψ (by norm_num) fun q hq =>
    ⟨integral_nonneg fun _ => sq_nonneg _,
      (integral_tanh_sq_sqrt_le (hr0 q hq)).trans (hr_le q hq)⟩
  exact ⟨q, hq, r q, hr0 q hq, hfix.symm, rfl⟩

end SpinGlasses
