/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedCramerRao
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightTangent
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The second moments of the derivative in the Parisi recursion grow strictly

Let `f` be a terminal function with bounded first and second derivatives and with
`f''(x) ≥ κ / cosh (k x)`. This file shows that all functions of the Parisi recursion with weights
in `[0, 1]` have the same property, with a constant that decreases exponentially in the total
variance. As a consequence, the second moments `Φ p` of the derivative at the level `p` grow
strictly: `Φ (p + 1) - Φ p` is at least a constant times the variance `δ p ^ 2` of the level.

For one level the difference is the variance of the derivative for a tilted Gaussian measure. The
inequality of Cramér and Rao bounds it from below by the square of the mean of the second
derivative.

## Main results

* `SpinGlasses.mul_inv_cosh_le_deriv_deriv_parisiRecursion`: the lower bound of the second
  derivative.
* `SpinGlasses.mul_sq_le_parisiDerivSecondMoment_succ_sub`: the growth of the second moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ κ k : ℝ}

/-- The constant for one more level. -/
private theorem exp_neg_mul_sum_range_succ (a : ℝ) (r : ℕ) (δ : ℕ → ℝ) :
    Real.exp (-(a * ∑ p ∈ Finset.range (r + 1), δ p ^ 2)) =
      Real.exp (-(a * ∑ p ∈ Finset.range r, δ (p + 1) ^ 2)) * Real.exp (-(a * δ 0 ^ 2)) := by
  rw [← Real.exp_add, Finset.sum_range_succ']
  ring_nf

/-- The tilted mean of a multiple of `(cosh (k ·))⁻¹` for one level of the recursion. -/
private theorem mul_inv_cosh_le_integral_tilted_parisiRecursion (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hκ : 0 ≤ κ) (r : ℕ) (ζ δ : ℕ → ℝ) (h0 : ζ 0 ∈ Icc (0 : ℝ) 1)
    (x : ℝ) :
    κ * Real.exp (-((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range (r + 1), δ p ^ 2)) *
        (Real.cosh (k * x))⁻¹ ≤
      ∫ z, κ * Real.exp (-((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ (p + 1) ^ 2)) *
        (Real.cosh (k * (x + δ 0 * z)))⁻¹ ∂(gaussianReal 0 1).tilted fun z =>
          ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * z) := by
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD r (fun p => ζ (p + 1)) fun p => δ (p + 1)
  rw [integral_const_mul, exp_neg_mul_sum_range_succ, ← mul_assoc, mul_assoc (κ * _)]
  exact mul_le_mul_of_nonneg_left (mul_inv_cosh_le_integral_comp_affine_tilted_gaussianReal h1 h2
    (by rw [abs_of_nonneg h0.1]; exact h0.2) x (δ 0) k) (by positivity)

/-- The multiples of the function `(cosh (k ·))⁻¹` are square integrable for finite measures. -/
private theorem memLp_const_mul_inv_cosh (μ : Measure ℝ) [IsFiniteMeasure μ] (a x s : ℝ) :
    MemLp (fun z => a * (Real.cosh (k * (x + s * z)))⁻¹) 2 μ := by
  have := Real.measurable_cosh
  refine (MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun z => ?_)).const_mul a
  rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.cosh_pos _).le)]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)

/-- **The lower bound `κ / cosh (k x)` of the second derivative passes through the recursion,** for
weights in `[0, 1]`. The constant `κ` decreases exponentially in the total variance. -/
theorem mul_inv_cosh_le_deriv_deriv_parisiRecursion (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hκ : 0 ≤ κ)
    (h : ∀ x, κ * (Real.cosh (k * x))⁻¹ ≤ deriv (deriv f) x) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x,
      κ * Real.exp (-((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ p ^ 2)) *
        (Real.cosh (k * x))⁻¹ ≤ deriv (deriv (parisiRecursion f r ζ δ)) x
  | 0, _, _, _, x => by simpa [parisiRecursion_zero] using h x
  | r + 1, ζ, δ, hζ, x => by
    obtain ⟨-, -, -, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have := isProbabilityMeasure_tilted_parisiRecursion hf.continuous.measurable
      (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    refine (mul_inv_cosh_le_integral_tilted_parisiRecursion hf hD hκ r ζ δ (hζ 0 r.succ_pos)
      x).trans ((integral_mono ((memLp_const_mul_inv_cosh _ _ _ _).integrable one_le_two) (.of_bound
        (Measurable.aestronglyMeasurable (by have := measurable_deriv (deriv (parisiRecursion f r
          (fun p => ζ (p + 1)) fun p => δ (p + 1))); fun_prop)) _ (ae_of_all _ fun z => h4 _))
        fun z => ?_).trans (integral_deriv_deriv_le_deriv_deriv_parisiRecursion_succ hf hD hf' hD₂ r
          (hζ 0 r.succ_pos).1 δ x))
    exact mul_inv_cosh_le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hκ h (fun p => δ (p + 1))
      (fun p hp => hζ _ (Nat.succ_lt_succ hp)) _

/-- The variance of `V'` for the tilted measure of one step with a weight in `[0, 1]` is at least
the square of the tilted mean of `V''`, times the variance of the step, if `V` is convex. -/
private theorem sq_mul_sq_integral_deriv_deriv_le {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (hD : ∀ x, |deriv V x| ≤ D) (hV' : Differentiable ℝ (deriv V))
    (hD₂ : ∀ x, |deriv (deriv V) x| ≤ D₂) (h0 : ∀ x, 0 ≤ deriv (deriv V) x) {t : ℝ} (ht : 0 ≤ t)
    (x s : ℝ) :
    s ^ 2 * (∫ z, deriv (deriv V) (x + s * z)
        ∂(gaussianReal 0 1).tilted fun z => t * V (x + s * z)) ^ 2 ≤
      ∫ z, deriv V (x + s * z) ^ 2 ∂(gaussianReal 0 1).tilted (fun z => t * V (x + s * z)) -
        (∫ z, deriv V (x + s * z) ∂(gaussianReal 0 1).tilted fun z => t * V (x + s * z)) ^ 2 := by
  obtain ⟨h1, h2⟩ := differentiable_and_deriv_const_mul_comp_affine hV t x s
  obtain ⟨h3, h4⟩ := differentiable_and_deriv_const_mul_comp_affine hV' (t * s) x s
  obtain ⟨h5, h6⟩ := differentiable_and_deriv_const_mul_comp_affine hV' 1 x s
  have hb (a : ℝ) {g : ℝ → ℝ} {c : ℝ} (hg : ∀ x, |g x| ≤ c) (z : ℝ) :
      |a * g (x + s * z)| ≤ |a| * c := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
  have hF (z : ℝ) : |deriv (fun z => t * V (x + s * z)) z| ≤ |t * s| * D := by
    rw [h2]; exact hb _ hD z
  have := isProbabilityMeasure_tilted (integrable_exp_gaussianReal_of_abs_deriv_le h1 hF)
  have h := sq_integral_deriv_tilted_gaussianReal_le_mul_variance h1 hF (by rw [h2]; exact h3)
    (D₂ := |t * s * s| * D₂) (by rw [h2, h4]; exact hb _ hD₂) h5
    (C := |1 * s| * D₂) (by rw [h6]; exact hb _ hD₂)
  rw [h2, h4, h6, variance_eq_sub (memLp_two_tilted_gaussianReal_of_isBigO h1 hF
    h5.continuous.measurable (isBigO_one_add_abs_of_forall_abs_le (hb 1 hD)))] at h
  simp only [one_mul, integral_const_mul, mul_pow, Pi.pow_apply] at h
  refine h.trans (mul_le_of_le_one_left ?_ (sub_le_self _ (mul_nonneg ?_ (integral_nonneg fun z =>
    h0 _))))
  · have h7 := variance_nonneg (fun z => deriv V (x + s * z))
      ((gaussianReal 0 1).tilted fun z => t * V (x + s * z))
    rwa [variance_eq_sub (memLp_two_tilted_gaussianReal_of_isBigO h1 hF (by
      have := measurable_deriv V; fun_prop) (isBigO_one_add_abs_of_forall_abs_le fun z => hD _))]
      at h7
  · rw [mul_assoc]
    exact mul_nonneg ht (mul_self_nonneg s)

/-- The growth of the second moments of the derivative at the first level. -/
private theorem mul_sq_le_parisiDerivSecondMoment_one_sub_zero (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hκ : 0 ≤ κ)
    (h : ∀ x, κ * (Real.cosh (k * x))⁻¹ ≤ deriv (deriv f) x) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ q < r + 1, ζ q ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    δ 0 ^ 2 * (κ * Real.exp (-((k ^ 2 / 2 + |k| * D) * ∑ q ∈ Finset.range (r + 1), δ q ^ 2)) *
      (Real.cosh (k * x))⁻¹) ^ 2 ≤
        parisiDerivSecondMoment f (r + 1) ζ δ 1 x - parisiDerivSecondMoment f (r + 1) ζ δ 0 x := by
  have hlow := mul_inv_cosh_le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hκ h
    (fun p => δ (p + 1)) fun p (hp : p < r) => hζ _ (Nat.succ_lt_succ hp)
  obtain ⟨e1, e2, e3, e4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
    (fun p => ζ (p + 1)) fun p => δ (p + 1)
  have := isProbabilityMeasure_tilted_parisiRecursion hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs r (fun p => ζ (p + 1))
    (fun p => δ (p + 1)) (ζ 0) x (δ 0)
  have h1 := sq_mul_sq_integral_deriv_deriv_le e1 e2 e3 e4 (fun x => le_trans (by
    have := (Real.cosh_pos (k * x)).le
    positivity) (hlow x)) (hζ 0 r.succ_pos).1 x (δ 0)
  have hderiv := congrFun (deriv_parisiRecursion hf hD (r + 1) ζ δ).2.2 x
  rw [parisiRecursionMean_succ, ← (deriv_parisiRecursion hf hD _ _ _).2.2] at hderiv
  rw [parisiDerivSecondMoment_succ_eq_integral f r.zero_le, parisiDerivSecondMoment_zero, hderiv]
  simp only [parisiDerivSecondMoment_zero]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (sq_nonneg _)).trans h1
  · have := (Real.cosh_pos (k * x)).le
    positivity
  · refine (mul_inv_cosh_le_integral_tilted_parisiRecursion hf hD hκ r ζ δ (hζ 0 r.succ_pos)
      x).trans (integral_mono ((memLp_const_mul_inv_cosh _ _ _ _).integrable one_le_two) (.of_bound
        (Measurable.aestronglyMeasurable (by have := measurable_deriv (deriv (parisiRecursion f r
          (fun p => ζ (p + 1)) fun p => δ (p + 1))); fun_prop)) _ (ae_of_all _ fun z => e4 _))
        fun z => hlow _)

/-- **The second moments of the derivative grow strictly.** If `f''(x) ≥ κ / cosh (k x)`, then the
difference of the second moments of the derivative at two consecutive levels is at least a constant
times the variance of the level. The constant depends only on the starting point, on the total
variance, and on the bounds of `f`. -/
theorem mul_sq_le_parisiDerivSecondMoment_succ_sub (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hκ : 0 ≤ κ)
    (h : ∀ x, κ * (Real.cosh (k * x))⁻¹ ≤ deriv (deriv f) x) :
    ∀ {p r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), p < r → (∀ q < r, ζ q ∈ Icc (0 : ℝ) 1) → ∀ x,
      δ p ^ 2 * (κ * Real.exp (-((k ^ 2 / 2 + |k| * D) * ∑ q ∈ Finset.range r, δ q ^ 2)) *
        (Real.cosh (k * x))⁻¹) ^ 2 ≤
          parisiDerivSecondMoment f r ζ δ (p + 1) x - parisiDerivSecondMoment f r ζ δ p x
  | _, 0, _, _, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | 0, _ + 1, _, δ, _, hζ, x =>
    mul_sq_le_parisiDerivSecondMoment_one_sub_zero hf hD hf' hD₂ hκ h δ hζ x
  | p + 1, r + 1, ζ, δ, hp, hζ, x => by
    have hp' := Nat.lt_of_succ_lt_succ hp
    have hm := hf.continuous.measurable
    have := isProbabilityMeasure_tilted_parisiRecursion hm
      (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    set ν := (gaussianReal 0 1).tilted fun z => ζ 0 * parisiRecursion f r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (x + δ 0 * z) with hν
    have hi (q : ℕ) : Integrable (fun z => parisiDerivSecondMoment f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) q (x + δ 0 * z)) ν := by
      refine .of_bound (Measurable.aestronglyMeasurable (by
        have := measurable_parisiDerivSecondMoment hm r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) q
        fun_prop)) (D ^ 2) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (parisiDerivSecondMoment_nonneg ..)]
      exact parisiDerivSecondMoment_le hf hD ..
    have hc := (memLp_const_mul_inv_cosh (k := k) ν (κ * Real.exp (-((k ^ 2 / 2 + |k| * D) *
      ∑ q ∈ Finset.range r, δ (q + 1) ^ 2))) x (δ 0)).integrable one_le_two
    have hle (z : ℝ) := mul_sq_le_parisiDerivSecondMoment_succ_sub hf hD hf' hD₂ hκ h
      (fun p => δ (p + 1)) hp' (fun q hq => hζ _ (Nat.succ_lt_succ hq)) (x + δ 0 * z)
    have hsq : Integrable (fun z => (κ * Real.exp (-((k ^ 2 / 2 + |k| * D) *
        ∑ q ∈ Finset.range r, δ (q + 1) ^ 2)) * (Real.cosh (k * (x + δ 0 * z)))⁻¹) ^ 2) ν :=
      (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).1 (memLp_const_mul_inv_cosh _ _ _ _)
    rw [parisiDerivSecondMoment_succ_eq_integral f (Nat.succ_le_of_lt hp'),
      parisiDerivSecondMoment_succ_eq_integral f hp'.le, ← hν, ← integral_sub (hi _) (hi _)]
    refine le_trans ?_ (integral_mono (hsq.const_mul _) ((hi _).sub (hi _)) hle)
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ ?_
      (mul_inv_cosh_le_integral_tilted_parisiRecursion hf hD hκ r ζ δ (hζ 0 r.succ_pos) x) 2)
      (sq_integral_le_integral_sq hsq)) (sq_nonneg _)
    have := (Real.cosh_pos (k * x)).le
    positivity

end SpinGlasses
