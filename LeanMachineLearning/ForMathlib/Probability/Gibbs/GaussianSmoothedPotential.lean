/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A potential with an averaged Gaussian variable in its argument

For a potential `u ≤ 0` with at most linear growth, `W(y) = log 𝔼 exp u (y + δ ξ)` is again such a
potential, where `ξ` is a standard Gaussian variable. Its derivative is the mean `A` of `u'` for the
law of `ξ` with the weight `exp (u (y + δ ξ))`, and `A' = T - A ^ 2`, where `T` is the mean of
`u'' + u' ^ 2` for the same law.

## Main definitions

* `ProbabilityTheory.IsSoftPotential`: nonpositive potentials with at most linear growth and two
  bounded derivatives.

## Main results

* `ProbabilityTheory.log_integral_exp_nonpos`: the potential is nonpositive if `u` is.
* `ProbabilityTheory.smoothedPotential_bounds`: bounds of `W`, `A` and `T`, and the derivative of
  `A`.
* `ProbabilityTheory.neg_mul_le_log_integral_exp_comp_shift`: lower bounds of `W (α x + z)` in `x`,
  also on a half-line.
* `ProbabilityTheory.hasFDerivAt_smoothedPotential`: the joint derivative in `δ` and in `y`.
* `ProbabilityTheory.continuous_smoothedPotential`: joint continuity in `δ` and in `y`.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

/-- A nonpositive potential with at most linear growth and two bounded derivatives. The constant `D`
bounds the growth and the derivatives. -/
structure IsSoftPotential (D : ℝ) (u : ℝ → ℝ) : Prop where
  /-- The potential is differentiable. -/
  differentiable : Differentiable ℝ u
  /-- The derivative is differentiable. -/
  differentiable_deriv : Differentiable ℝ (deriv u)
  /-- The potential is nonpositive. -/
  nonpos : ∀ y, u y ≤ 0
  /-- The potential decreases at most linearly. -/
  growth : ∀ y, -D * (1 + |y|) ≤ u y
  /-- The first derivative is bounded. -/
  abs_deriv_le : ∀ y, |deriv u y| ≤ D
  /-- The second derivative is bounded. -/
  abs_deriv_deriv_le : ∀ y, |deriv (deriv u) y| ≤ D

variable {u : ℝ → ℝ} {D : ℝ}

/-- The logarithm of `∫ exp f` is nonpositive for `f ≤ 0` and a probability measure. No
measurability or integrability is needed. -/
theorem log_integral_exp_nonpos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsZeroOrProbabilityMeasure μ] {f : α → ℝ} (hf : ∀ᵐ x ∂μ, f x ≤ 0) :
    Real.log (∫ x, Real.exp (f x) ∂μ) ≤ 0 := by
  refine Real.log_nonpos (integral_nonneg fun x => (Real.exp_pos _).le) ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le) (integrable_const 1)
    (hf.mono fun x hx => Real.exp_le_one_iff.2 hx)).trans ?_
  simp

/-- A lower bound of the potential, from a lower bound of `u` on the line `y + δ ξ`. The proof is
the convexity of the exponential function. -/
theorem neg_mul_le_log_integral_exp_comp_add_mul {L : NNReal} (hL : LipschitzWith L u) {δ y c : ℝ}
    (hD0 : 0 ≤ D) (h : ∀ ξ, -D * (c + |δ| * |ξ|) ≤ u (y + δ * ξ)) :
    -(D * (c + |δ|)) ≤ Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) := by
  have hi : Integrable (fun ξ => Real.exp (u (y + δ * ξ))) (gaussianReal 0 1) := by
    simpa only [one_mul] using hL.integrable_exp_mul_gaussianReal 1 y δ
  have hui := hL.integrable_comp_add_mul_gaussianReal y δ
  have h1 : Integrable (fun ξ : ℝ => |ξ|) (gaussianReal 0 1) := IsGaussian.integrable_id.abs
  refine le_trans ?_ ((integral_mono (((integrable_const c).add (h1.const_mul |δ|)).const_mul (-D))
    hui h).trans (integral_le_log_integral_exp hui hi))
  simp only [Pi.add_apply, neg_mul, integral_neg, neg_le_neg_iff]
  rw [integral_const_mul, integral_const_add_of_isProbabilityMeasure _ _ _ (h1.const_mul _),
    integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_of_le_one_right (abs_nonneg δ) integral_abs_gaussianReal_le_one) c) hD0

/-- **Bounds of the potential with a shifted and scaled argument.** Let `u y ≥ -D (1 + |y|)`, and
let `|α| ≤ 1`. Then the potential at `α x + z` is at least `-b (1 + |x|)` with
`b = D (1 + |z| + |δ|)`. If `u ≥ -D` on `[0, ∞)` and `α ≥ 0`, it is at least `-b` for `x ≥ 0`. If
`u ≥ -D` on `(-∞, 0]`, the same holds for `x ≤ 0`. -/
theorem neg_mul_le_log_integral_exp_comp_shift {L : NNReal} (hL : LipschitzWith L u)
    (huD : ∀ y, -D * (1 + |y|) ≤ u y) {α δ z b : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hD0 : 0 ≤ D)
    (hb : b = D * (1 + |z| + |δ|)) :
    (∀ x, -b * (1 + |x|) ≤
      Real.log (∫ ξ, Real.exp (u (α * x + z + δ * ξ)) ∂gaussianReal 0 1)) ∧
    (((∀ y, 0 ≤ y → -D ≤ u y) ∨ ∀ y, y ≤ 0 → -D ≤ u y) →
      (∀ x, 0 ≤ x → -b ≤ Real.log (∫ ξ, Real.exp (u (α * x + z + δ * ξ)) ∂gaussianReal 0 1)) ∨
      ∀ x, x ≤ 0 → -b ≤ Real.log (∫ ξ, Real.exp (u (α * x + z + δ * ξ)) ∂gaussianReal 0 1)) := by
  subst hb
  refine ⟨fun x => ?_, ?_⟩
  · refine le_trans ?_ (neg_mul_le_log_integral_exp_comp_add_mul (c := 1 + |x| + |z|) hL hD0
      fun ξ => le_trans ?_ (huD _))
    · rw [neg_mul, neg_le_neg_iff, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hD0
      nlinarith only [abs_nonneg x, mul_nonneg (abs_nonneg x) (abs_nonneg z),
        mul_nonneg (abs_nonneg x) (abs_nonneg δ)]
    · rw [neg_mul, neg_mul, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_left ?_ hD0
      have h1 := abs_add_three (α * x) z (δ * ξ)
      rw [abs_mul, abs_mul, abs_of_nonneg hα] at h1
      linarith only [h1, mul_le_of_le_one_left (abs_nonneg x) hα1]
  · refine Or.imp (fun h x hx => ?_) fun h x hx => ?_
    all_goals
      refine neg_mul_le_log_integral_exp_comp_add_mul hL hD0 fun ξ => ?_
      have h1 : |δ * ξ| = |δ| * |ξ| := abs_mul _ _
      have h2 := abs_nonneg (δ * ξ)
      have h3 : D ≤ D * (1 + |z| + |δ| * |ξ|) := le_mul_of_one_le_right hD0 (by
        linarith only [h1, h2, abs_nonneg z])
      rcases le_total 0 (α * x + z + δ * ξ) with h0 | h0
    · linarith only [h _ h0, h3]
    · refine le_trans ?_ (huD _)
      rw [abs_of_nonpos h0, ← h1]
      exact mul_le_mul_of_nonpos_left (by
        linarith only [mul_nonneg hα hx, neg_abs_le z, neg_abs_le (δ * ξ)]) (neg_nonpos.2 hD0)
    · refine le_trans ?_ (huD _)
      rw [abs_of_nonneg h0, ← h1]
      exact mul_le_mul_of_nonpos_left (by
        linarith only [mul_nonpos_of_nonneg_of_nonpos hα hx, le_abs_self z,
          le_abs_self (δ * ξ)]) (neg_nonpos.2 hD0)
    · linarith only [h _ h0, h3]

/-- The potential `W = log 𝔼 exp u (y + δ ξ)`: bounds, and the second derivative. -/
theorem smoothedPotential_bounds (hu : IsSoftPotential D u) {δ B : ℝ} (hδ : |δ| ≤ B) {A T : ℝ → ℝ}
    (hA : ∀ y, A y = ∫ ξ, deriv u (y + δ * ξ) ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ))
    (hT : ∀ y, T y = ∫ ξ, (deriv (deriv u) (y + δ * ξ) + deriv u (y + δ * ξ) ^ 2)
      ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ)) (y : ℝ) :
    Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) ≤ 0 ∧
    -(D * (1 + B)) * (1 + |y|) ≤ Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) ∧
    |A y| ≤ D ∧ |T y| ≤ D + D ^ 2 ∧ HasDerivAt A (T y - A y ^ 2) y := by
  obtain ⟨hu, hu', hu0, huD, hD, hD₂⟩ := hu
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hL := hu.lipschitzWith_of_abs_deriv_le hD
  have hi (y) : Integrable (fun ξ => Real.exp (u (y + δ * ξ))) (gaussianReal 0 1) := by
    simpa only [one_mul] using hL.integrable_exp_mul_gaussianReal 1 y δ
  have hν (y) : IsProbabilityMeasure ((gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ)) :=
    isProbabilityMeasure_tilted (hi y)
  refine ⟨log_integral_exp_nonpos (ae_of_all _ fun ξ => hu0 _), ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ ((neg_mul_le_log_integral_exp_comp_shift (α := 1) (z := 0) (δ := δ) hL huD
      zero_le_one le_rfl hD0 rfl).1 y |>.trans_eq (by simp only [one_mul, add_zero]))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left
      (by rw [abs_zero]; linarith only [hδ]) hD0)) (by positivity)
  · rw [hA]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ))
      (f := fun ξ => deriv u (y + δ * ξ)) (ae_of_all _ fun ξ => hD _)
  · rw [hT]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ))
      (f := fun ξ => deriv (deriv u) (y + δ * ξ) + deriv u (y + δ * ξ) ^ 2)
      (ae_of_all _ fun ξ => abs_deriv_deriv_add_sq_deriv_le hD hD₂ _)
  · have h2 := (hasDerivAt_log_integral_exp_comp_add_gaussianReal hu hu' hu0 hD hD₂ δ y).2.2
    have eA : A = fun y => (∫ ξ, deriv u (y + δ * ξ) * Real.exp (u (y + δ * ξ))
        ∂gaussianReal 0 1) / ∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1 := funext fun y => by
      rw [hA, integral_tilted_eq_inv_smul, smul_eq_mul, ← div_eq_inv_mul]
      simp only [smul_eq_mul, mul_comm]
    have eT : T y = (∫ ξ, (deriv (deriv u) (y + δ * ξ) + deriv u (y + δ * ξ) ^ 2) *
        Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) /
          ∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1 := by
      rw [hT, integral_tilted_eq_inv_smul, smul_eq_mul, ← div_eq_inv_mul]
      simp only [smul_eq_mul, mul_comm]
    rw [eT, eA]
    exact h2

/-- The joint derivative of the potential in the standard deviation and in the argument. -/
theorem hasFDerivAt_smoothedPotential (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hD : ∀ y, |deriv u y| ≤ D)
    (hD₂ : ∀ y, |deriv (deriv u) y| ≤ D) {δ δ' : ℝ → ℝ} {r : ℝ}
    (hδ : ∀ᶠ r in 𝓝 r, HasDerivAt δ (δ' r) r) (hδ' : ContinuousAt δ' r) (y : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ =>
        Real.log (∫ ξ, Real.exp (u (z.2 + δ z.1 * ξ)) ∂gaussianReal 0 1))
      ((δ r * δ' r * ∫ ξ, (deriv (deriv u) (y + δ r * ξ) + deriv u (y + δ r * ξ) ^ 2)
          ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ r * ξ)) • .fst ℝ ℝ ℝ +
        (∫ ξ, deriv u (y + δ r * ξ) ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ r * ξ)) •
          .snd ℝ ℝ ℝ) (r, y) := by
  have h := hasFDerivAt_logMeanExp_gaussianReal_path (U := fun _ => u) (V := fun _ _ => 0) (M := 0)
    (.of_forall fun r y => by
      rw [zero_smul, zero_add]
      exact (hu y).hasDerivAt.comp_hasFDerivAt (r, y) hasFDerivAt_snd)
    (.of_forall fun _ _ => by simp) (.of_forall fun _ => hD) hu' hD₂ hδ hδ' 1 y
  simpa only [logMeanExp_one, one_mul, zero_add, integral_const_mul] using h

/-- **Joint continuity in the argument and in the standard deviation.** The potential is continuous
in `(y, δ)`, and so are the means of continuous bounded functions for the law of `ξ` with the weight
`exp (u (y + δ ξ))`. The standard deviation may be `0`. -/
theorem continuous_smoothedPotential {L : NNReal} (hL : LipschitzWith L u) :
    (Continuous fun z : ℝ × ℝ =>
      Real.log (∫ ξ, Real.exp (u (z.1 + z.2 * ξ)) ∂gaussianReal 0 1)) ∧
    ∀ {f : ℝ → ℝ} {C : ℝ}, Continuous f → (∀ y, |f y| ≤ C) → Continuous fun z : ℝ × ℝ =>
      ∫ ξ, f (z.1 + z.2 * ξ) ∂(gaussianReal 0 1).tilted fun ξ => u (z.1 + z.2 * ξ) := by
  constructor
  · have h := (continuous_logMeanExp_gaussianReal (U := fun _ : ℝ => u) (δ := fun d => d)
      (hL.continuous.comp continuous_snd) (fun _ => hL) continuous_id 1).comp continuous_swap
    simpa only [logMeanExp_one, comp_def, Prod.fst_swap, Prod.snd_swap] using h
  · intro f C hf hC
    have h := (continuous_integral_tilted_gaussianReal (U := fun _ : ℝ => u) (A := fun _ => f)
      (δ := fun d => d) (hL.continuous.comp continuous_snd) (fun _ => hL)
      (hf.comp continuous_snd) (fun _ => hC) continuous_id 1).comp continuous_swap
    simpa only [one_mul, comp_def, Prod.fst_swap, Prod.snd_swap] using h

/-- The potential is measurable. -/
theorem measurable_log_integral_exp_smoothed {u : ℝ → ℝ} (hu : Measurable u)
    (δ : ℝ) : Measurable fun y => Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) := by
  have h : Measurable fun z : ℝ × ℝ => Real.exp (u (z.1 + δ * z.2)) :=
    (hu.comp (by fun_prop)).exp
  exact h.stronglyMeasurable.integral_prod_right'.measurable.log

end ProbabilityTheory
