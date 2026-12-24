/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.SpecialFunctions.Sqrt

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAverageRatio
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The mean squared derivative of a Gaussian smoothing along a line of constant total variance

Let `z` and `ξ` be independent standard Gaussian variables, and let `a₁(s, y)` be the logarithmic
derivative in `y` of `𝔼_ξ f(y + s ξ)`. This file differentiates `𝔼_z a₁(√(ρ - q), √q z) ^ 2` in
`q`, for a fixed total variance `ρ`. With `d = ∂a₁ / ∂y` the derivative is
`𝔼_z (d ^ 2 - 2 a₁ ^ 2 d)`: the terms with third derivatives cancel.

## Main results

* `HasDerivAt.comp_of_continuous_partial`: the chain rule for a function of two real variables with
  continuous partial derivatives.
* `ProbabilityTheory.IsLogBoundedDerivSeq.hasDerivAt_integral_ratio_one_sq_overlap`: the
  derivative.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

/-- **The chain rule for a function of two real variables with continuous partial derivatives.** -/
theorem HasDerivAt.comp_of_continuous_partial {H H₁ H₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ s t, HasDerivAt (fun s => H s t) (H₁ s t) s)
    (h₂ : ∀ s t, HasDerivAt (fun t => H s t) (H₂ s t) t)
    (c₁ : Continuous fun p : ℝ × ℝ => H₁ p.1 p.2) (c₂ : Continuous fun p : ℝ × ℝ => H₂ p.1 p.2)
    {s t : ℝ → ℝ} {s' t' x : ℝ} (hs : HasDerivAt s s' x) (ht : HasDerivAt t t' x) :
    HasDerivAt (fun x => H (s x) (t x)) (s' * H₁ (s x) (t x) + t' * H₂ (s x) (t x)) x := by
  have hc : Continuous fun c : ℝ => ContinuousLinearMap.toSpanSingleton ℝ c :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (s x, t x)) (f := H)
    (f₁ := fun s t => ContinuousLinearMap.toSpanSingleton ℝ (H₁ s t))
    (f₂ := fun s t => ContinuousLinearMap.toSpanSingleton ℝ (H₂ s t))
    (.of_forall fun v => (h₁ v.1 v.2).hasFDerivAt) (.of_forall fun v => (h₂ v.1 v.2).hasFDerivAt)
    (hc.comp c₁).continuousAt (hc.comp c₂).continuousAt
  exact (HasFDerivAt.comp_hasDerivAt (f := fun x => (s x, t x)) x h.hasFDerivAt
    (hs.prodMk ht)).congr_deriv (by simp [Function.HasUncurry.uncurry])

namespace ProbabilityTheory

section BoundedContinuous

variable {F : ℝ → ℝ → ℝ} {R : ℝ}

/-- The average of a bounded continuous function at a scaled Gaussian variable is continuous in the
scale and in the parameter. -/
private theorem continuous_integral_comp_scale (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hb : ∀ t y, |F t y| ≤ R) :
    Continuous fun p : ℝ × ℝ => ∫ z, F p.2 (p.1 * z) ∂gaussianReal 0 1 :=
  continuous_of_dominated (bound := fun _ => R)
    (fun p => (hF.comp
      (by fun_prop : Continuous fun z : ℝ => (p.2, p.1 * z))).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => hb _ _) (integrable_const _)
    (ae_of_all _ fun z => hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, p.1 * z)))

private theorem integrable_comp_scale (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hb : ∀ t y, |F t y| ≤ R) (s t : ℝ) :
    Integrable (fun z => F t (s * z)) (gaussianReal 0 1) :=
  Integrable.of_bound (hF.comp
    (by fun_prop : Continuous fun z : ℝ => (t, s * z))).aestronglyMeasurable R
    (ae_of_all _ fun _ => hb _ _)

end BoundedContinuous

namespace IsLogBoundedDerivSeq

variable {f : ℕ → ℝ → ℝ} {B C : ℝ}

local notation "a[" f ", " j "]" => gaussianAverageRatio f j

/-- Bounds for the second derivative of `(a 1)²` in the point, and for its derivative in the
variance of the noise. -/
private theorem abs_ratio_one_sq_derivatives_le (h : IsLogBoundedDerivSeq 4 f B C) (t y : ℝ) :
    |2 * (a[f, 2] t y - a[f, 1] t y ^ 2) ^ 2 + 2 * a[f, 1] t y * (a[f, 3] t y -
        a[f, 2] t y * a[f, 1] t y - 2 * a[f, 1] t y * (a[f, 2] t y - a[f, 1] t y ^ 2))| ≤
      100 * (C + C ^ 2 + C ^ 3 + C ^ 4) ∧
    |2 * a[f, 1] t y * (a[f, 3] t y - a[f, 1] t y * a[f, 2] t y)| ≤
      100 * (C + C ^ 2 + C ^ 3 + C ^ 4) := by
  have hC0 := h.bound_nonneg
  have nm {x y X Y : ℝ} (h : ‖x‖ ≤ X) (h' : ‖y‖ ≤ Y) : ‖x * y‖ ≤ X * Y := norm_mul_le_of_le h h'
  have np {x X : ℝ} (h : ‖x‖ ≤ X) : ‖x ^ 2‖ ≤ X ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have b1 : ‖a[f, 1] t y‖ ≤ C := h.abs_ratio_le (by norm_num) t y
  have b2 : ‖a[f, 2] t y‖ ≤ C := h.abs_ratio_le (by norm_num) t y
  have b3 : ‖a[f, 3] t y‖ ≤ C := h.abs_ratio_le (by norm_num) t y
  have n2 : ‖(2 : ℝ)‖ ≤ 2 := by simp
  have d := norm_sub_le_of_le b2 (np b1)
  constructor
  · refine (norm_add_le_of_le (nm n2 (np d)) (nm (nm n2 b1) (norm_sub_le_of_le
      (norm_sub_le_of_le b3 (nm b2 b1)) (nm (nm n2 b1) d)))).trans ?_
    nlinarith only [hC0, pow_nonneg hC0 2, pow_nonneg hC0 3, pow_nonneg hC0 4]
  · refine (nm (nm n2 b1) (norm_sub_le_of_le b3 (nm b1 b2))).trans ?_
    nlinarith only [hC0, pow_nonneg hC0 2, pow_nonneg hC0 3, pow_nonneg hC0 4]

/-- The derivative of the mean of `(a 1)²` in the standard deviation of the point. -/
private theorem hasDerivAt_integral_ratio_one_sq_scale (h : IsLogBoundedDerivSeq 4 f B C)
    (s t : ℝ) : HasDerivAt (fun s => ∫ z, a[f, 1] t (s * z) ^ 2 ∂gaussianReal 0 1)
      (s * ∫ z, (2 * (a[f, 2] t (s * z) - a[f, 1] t (s * z) ^ 2) ^ 2 +
        2 * a[f, 1] t (s * z) * (a[f, 3] t (s * z) - a[f, 2] t (s * z) * a[f, 1] t (s * z) -
          2 * a[f, 1] t (s * z) * (a[f, 2] t (s * z) - a[f, 1] t (s * z) ^ 2)))
            ∂gaussianReal 0 1) s := by
  have h1 (y : ℝ) := h.hasDerivAt_ratio (j := 1) (by norm_num) t y
  have h2 (y : ℝ) := h.hasDerivAt_ratio (j := 2) (by norm_num) t y
  have g1 (y : ℝ) : HasDerivAt (fun y => a[f, 1] t y ^ 2)
      (2 * a[f, 1] t y * (a[f, 2] t y - a[f, 1] t y ^ 2)) y :=
    ((h1 y).pow 2).congr_deriv (by push_cast; ring)
  have g2 (y : ℝ) : HasDerivAt (fun y => 2 * a[f, 1] t y * (a[f, 2] t y - a[f, 1] t y ^ 2)) _ y :=
    (((h1 y).const_mul 2).mul ((h2 y).sub ((h1 y).pow 2))).congr_deriv
      (g' := 2 * (a[f, 2] t y - a[f, 1] t y ^ 2) ^ 2 + 2 * a[f, 1] t y * (a[f, 3] t y -
        a[f, 2] t y * a[f, 1] t y - 2 * a[f, 1] t y * (a[f, 2] t y - a[f, 1] t y ^ 2)))
      (by simp only [Pi.sub_apply, Pi.pow_apply]; push_cast; ring)
  simpa only [add_zero] using hasDerivAt_integral_comp_affine_gaussianReal_of_bounded g1 g2
    (fun y => (h.abs_ratio_one_sq_derivatives_le t y).1) 0 s

/-- The derivative of the mean of `(a 1)²` in the standard deviation of the noise. -/
private theorem hasDerivAt_integral_ratio_one_sq_std (h : IsLogBoundedDerivSeq 4 f B C)
    (hE : Continuous fun p : ℝ × ℝ =>
      2 * a[f, 1] p.1 p.2 * (a[f, 3] p.1 p.2 - a[f, 1] p.1 p.2 * a[f, 2] p.1 p.2)) (s t : ℝ) :
    HasDerivAt (fun t => ∫ z, a[f, 1] t (s * z) ^ 2 ∂gaussianReal 0 1)
      (t * ∫ z, 2 * a[f, 1] t (s * z) *
        (a[f, 3] t (s * z) - a[f, 1] t (s * z) * a[f, 2] t (s * z)) ∂gaussianReal 0 1) t := by
  have bE (t y : ℝ) := (h.abs_ratio_one_sq_derivatives_le t y).2
  have g3 (t y : ℝ) : HasDerivAt (fun t => a[f, 1] t y ^ 2)
      (t * (2 * a[f, 1] t y * (a[f, 3] t y - a[f, 1] t y * a[f, 2] t y))) t :=
    ((h.hasDerivAt_ratio_std (j := 1) (by norm_num) t y).pow 2).congr_deriv (by push_cast; ring)
  have i1 (t : ℝ) := h.integrable_ratio_sq (j := 1) (by norm_num) t s
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => (|t| + 1) * (100 * (C + C ^ 2 + C ^ 3 + C ^ 4)))
    (F' := fun t z => t * (2 * a[f, 1] t (s * z) *
      (a[f, 3] t (s * z) - a[f, 1] t (s * z) * a[f, 2] t (s * z))))
    (Metric.ball_mem_nhds t one_pos) (.of_forall fun t => (i1 t).aestronglyMeasurable) (i1 t)
    ((integrable_comp_scale hE bE s t).const_mul t).aestronglyMeasurable
    (ae_of_all _ fun z x hx => ?_) (integrable_const _)
    (ae_of_all _ fun z x _ => g3 x (s * z))).2
  refine norm_mul_le_of_le ?_ (bE _ _)
  have h1 := abs_sub_abs_le_abs_sub x t
  rw [Metric.mem_ball, Real.dist_eq] at hx
  rw [Real.norm_eq_abs]
  linarith only [h1, hx]

/-- **The derivative along a line of constant total variance.** Let `a j` be the quotients of the
Gaussian averages at `y + s ξ`, so that `a 1` is the logarithmic derivative of the average of `f 0`
and `d = a 2 - (a 1)²` is its second logarithmic derivative. Then the mean of `(a 1)²` at the
standard deviation `√(ρ - q)` and the point `√q z` has the derivative `𝔼 (d² - 2 (a 1)² d)` in `q`,
for `0 < q < ρ`. -/
theorem hasDerivAt_integral_ratio_one_sq_overlap (h : IsLogBoundedDerivSeq 4 f B C) {q ρ : ℝ}
    (hq : 0 < q) (hqρ : q < ρ) :
    HasDerivAt (fun q => ∫ z, a[f, 1] √(ρ - q) (√q * z) ^ 2 ∂gaussianReal 0 1)
      (∫ z, ((a[f, 2] √(ρ - q) (√q * z) - a[f, 1] √(ρ - q) (√q * z) ^ 2) ^ 2 -
        2 * a[f, 1] √(ρ - q) (√q * z) ^ 2 *
          (a[f, 2] √(ρ - q) (√q * z) - a[f, 1] √(ρ - q) (√q * z) ^ 2)) ∂gaussianReal 0 1) q := by
  have c1 := h.continuous_ratio (j := 1) (by norm_num)
  have c2 := h.continuous_ratio (j := 2) (by norm_num)
  have c3 := h.continuous_ratio (j := 3) (by norm_num)
  have bG (t y : ℝ) := (h.abs_ratio_one_sq_derivatives_le t y).1
  have bE (t y : ℝ) := (h.abs_ratio_one_sq_derivatives_le t y).2
  have cG : Continuous fun p : ℝ × ℝ => 2 * (a[f, 2] p.1 p.2 - a[f, 1] p.1 p.2 ^ 2) ^ 2 +
      2 * a[f, 1] p.1 p.2 * (a[f, 3] p.1 p.2 - a[f, 2] p.1 p.2 * a[f, 1] p.1 p.2 -
        2 * a[f, 1] p.1 p.2 * (a[f, 2] p.1 p.2 - a[f, 1] p.1 p.2 ^ 2)) := by fun_prop
  have cE : Continuous fun p : ℝ × ℝ =>
      2 * a[f, 1] p.1 p.2 * (a[f, 3] p.1 p.2 - a[f, 1] p.1 p.2 * a[f, 2] p.1 p.2) := by fun_prop
  have hs := Real.sqrt_pos.2 hq
  have ht := Real.sqrt_pos.2 (sub_pos.2 hqρ)
  refine (HasDerivAt.comp_of_continuous_partial h.hasDerivAt_integral_ratio_one_sq_scale
    (h.hasDerivAt_integral_ratio_one_sq_std cE)
    (continuous_fst.mul (continuous_integral_comp_scale cG bG))
    (continuous_snd.mul (continuous_integral_comp_scale cE bE)) (Real.hasDerivAt_sqrt hq.ne')
    (((hasDerivAt_id q).const_sub ρ).sqrt (sub_pos.2 hqρ).ne')).congr_deriv ?_
  have e (A A' : ℝ) : 1 / (2 * √q) * (√q * A) + -1 / (2 * √(ρ - id q)) * (√(ρ - id q) * A') =
      1 / 2 * A - 1 / 2 * A' := by
    simp only [id]
    field_simp
    ring
  rw [e, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_comp_scale cG bG _ _).const_mul _)
      ((integrable_comp_scale cE bE _ _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [id]
  ring

end IsLogBoundedDerivSeq

end ProbabilityTheory
