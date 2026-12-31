/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.BoundedDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# The log-mean-exponential of a function of a noisy point

Let `Z` be a random variable (the noise) and `t` a weight. This file studies the operator that
replaces a function `U` by `x ↦ logMeanExp (U (x + Z)) μ t`, that is, by
`x ↦ t⁻¹ log 𝔼 exp (t U(x + Z))`, or by `x ↦ 𝔼 U(x + Z)` if `t = 0`. No property of the law of `Z`
is used, except that the means are finite. The tilted law at `x` is the law with the density
`exp (t U(x + Z))`, up to normalization; write `⟨·⟩_x` for its mean.

## Main declarations

* `ProbabilityTheory.lipschitzWith_logMeanExp_comp_add`: the operator preserves Lipschitz constants.
* `ProbabilityTheory.hasFDerivAt_logMeanExp_comp_add`,
  `ProbabilityTheory.hasFDerivAt_integral_tilted_comp_add`: the first and second derivatives for a
  function `U` on a normed space.
* `ProbabilityTheory.hasDerivAt_logMeanExp_comp_add`: on `ℝ`, the derivative is `⟨U'(x + Z)⟩_x`.
* `ProbabilityTheory.hasDerivAt_integral_tilted_comp_add`: the second derivative is
  `⟨U'' + t U' ^ 2⟩_x - t ⟨U'⟩_x ^ 2`.
* `ProbabilityTheory.deriv_deriv_logMeanExp_comp_add`: if `W` is the new function, then
  `W'' + t W' ^ 2 = ⟨U'' + t U' ^ 2⟩_x`.
* `ProbabilityTheory.abs_deriv_deriv_logMeanExp_comp_add_le`: it is at most `D₂ + 2 |t| D ^ 2` if
  `|U'| ≤ D` and `|U''| ≤ D₂`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : ℝ}

/-- **Averaging over noise preserves Lipschitz constants,** for the log-mean-exponential with any
weight and for noise in a normed group. -/
theorem lipschitzWith_logMeanExp_comp_add [IsProbabilityMeasure μ] {E : Type*}
    [SeminormedAddCommGroup E] {U : E → ℝ} {K : ℝ≥0} (hU : LipschitzWith K U) {Z : Ω → E}
    (h0 : t = 0 → ∀ x, Integrable (fun ω => U (x + Z ω)) μ)
    (hi : ∀ x, Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    LipschitzWith K fun x => logMeanExp (fun ω => U (x + Z ω)) μ t :=
  .of_dist_le_mul fun x y => abs_logMeanExp_sub_le (h0 · x) (hi x) (h0 · y) (hi y)
    (ae_of_all _ fun ω => by simpa [Real.dist_eq] using hU.dist_le_mul (x + Z ω) (y + Z ω))

section FrechetDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → ℝ} {U' : E → E →L[ℝ] ℝ}
  {D : ℝ} {Z : Ω → E} [MeasurableSpace E] [BorelSpace E]

/-- **The Fréchet derivative in the starting point:** the derivative of
`x ↦ logMeanExp (U (x + Z))` is the mean of `U' (x + Z)` under the measure tilted by `t U(x + Z)`.
The noise `Z` is a random vector with any law. -/
theorem hasFDerivAt_logMeanExp_comp_add [IsProbabilityMeasure μ]
    (hU : ∀ x, HasFDerivAt U (U' x) x) (hUm : StronglyMeasurable U') (hD : ∀ x, ‖U' x‖ ≤ D)
    (hZ : AEMeasurable Z μ) {x : E} (h0 : t = 0 → Integrable (fun ω => U (x + Z ω)) μ)
    (hi : Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    HasFDerivAt (fun x => logMeanExp (fun ω => U (x + Z ω)) μ t)
      (∫ ω, U' (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)) x := by
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun x => (hU x).continuousAt
  exact hasFDerivAt_logMeanExp_of_norm_le (W := fun x ω => U (x + Z ω))
    (W' := fun x ω => U' (x + Z ω))
    (ae_of_all _ fun ω x => (hasFDerivAt_comp_add_right (Z ω)).2 (hU _))
    (ae_of_all _ fun ω x => hD _)
    (fun x => (hUc.measurable.comp_aemeasurable (hZ.const_add x)).aestronglyMeasurable)
    (hUm.aestronglyMeasurable.comp_aemeasurable (hZ.const_add x)) h0 hi

/-- **The Fréchet derivative of a tilted mean in the starting point:** the mean of a bounded
function `A` with a bounded derivative under the measure tilted by `t U(x + Z)` has the derivative
`⟨A'⟩_x + t (⟨U' ⊗ A⟩_x - ⟨U'⟩_x ⊗ ⟨A⟩_x)`. For `A = U'` this is the second derivative of the
log-mean-exponential: the mean of the second derivative plus `t` times the covariance of `U'`. -/
theorem hasFDerivAt_integral_tilted_comp_add [SecondCountableTopology E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [IsProbabilityMeasure μ]
    (hU : ∀ x, HasFDerivAt U (U' x) x) (hUm : StronglyMeasurable U')
    (hD : ∀ x, ‖U' x‖ ≤ D) {A : E → F} {A' : E → E →L[ℝ] F} (hA : ∀ x, HasFDerivAt A (A' x) x)
    (hAm : StronglyMeasurable A') {C C' : ℝ} (hC : ∀ x, ‖A x‖ ≤ C) (hC' : ∀ x, ‖A' x‖ ≤ C')
    (hZ : AEMeasurable Z μ) {x : E} (hi : Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    HasFDerivAt (fun x => ∫ ω, A (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω))
      ((∫ ω, A' (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)) +
        t • ((∫ ω, (U' (x + Z ω)).smulRight (A (x + Z ω)) ∂μ.tilted fun ω => t * U (x + Z ω)) -
          (∫ ω, U' (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)).smulRight
            (∫ ω, A (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)))) x := by
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun x => (hU x).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  exact hasFDerivAt_integral_tilted_of_norm_le (W := fun x ω => U (x + Z ω))
    (W' := fun x ω => U' (x + Z ω)) (G := fun x ω => A (x + Z ω)) (G' := fun x ω => A' (x + Z ω))
    (ae_of_all _ fun ω x => (hasFDerivAt_comp_add_right (Z ω)).2 (hU _))
    (ae_of_all _ fun ω x => hD _)
    (fun x => (hUc.measurable.comp_aemeasurable (hZ.const_add x)).aestronglyMeasurable)
    (hUm.aestronglyMeasurable.comp_aemeasurable (hZ.const_add x)) hi
    (ae_of_all _ fun ω x => (hasFDerivAt_comp_add_right (Z ω)).2 (hA _))
    (ae_of_all _ fun ω x => hC _) (ae_of_all _ fun ω x => hC' _)
    (fun x => hAc.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable (hZ.const_add x))
    (hAm.aestronglyMeasurable.comp_aemeasurable (hZ.const_add x))

end FrechetDerivatives

section Derivatives

variable {U : ℝ → ℝ} {D : ℝ} {Z : Ω → ℝ}

private theorem stronglyMeasurable_toSpanSingleton_deriv (f : ℝ → ℝ) :
    StronglyMeasurable fun x => ContinuousLinearMap.toSpanSingleton ℝ (deriv f x) :=
  ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.measurable.comp
    (measurable_deriv f)).stronglyMeasurable

private theorem integral_toSpanSingleton (f : Ω → ℝ) (ν : Measure Ω) :
    ∫ ω, ContinuousLinearMap.toSpanSingleton ℝ (f ω) ∂ν =
      ContinuousLinearMap.toSpanSingleton ℝ (∫ ω, f ω ∂ν) :=
  (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry.integral_comp_comm f

/-- **The derivative in the starting point** (the first identity in (3.2) of the perceptron paper,
for noise with any law): the derivative of `x ↦ logMeanExp (U (x + Z))` is the mean of `U' (x + Z)`
under the measure tilted by `t U(x + Z)`. -/
theorem hasDerivAt_logMeanExp_comp_add [IsProbabilityMeasure μ] (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hZ : AEMeasurable Z μ) {x : ℝ}
    (h0 : t = 0 → Integrable (fun ω => U (x + Z ω)) μ)
    (hi : Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    HasDerivAt (fun x => logMeanExp (fun ω => U (x + Z ω)) μ t)
      (∫ ω, deriv U (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)) x := by
  have h := hasFDerivAt_logMeanExp_comp_add
    (U' := fun x => ContinuousLinearMap.toSpanSingleton ℝ (deriv U x)) (fun x => (hU x).hasDerivAt)
    (stronglyMeasurable_toSpanSingleton_deriv U)
    (fun x => (ContinuousLinearMap.norm_toSpanSingleton _).trans_le (hD x)) hZ h0 hi
  exact h.hasDerivAt.congr_deriv (by simp [integral_toSpanSingleton])

/-- The derivative of a log-mean-exponential over noise inherits the bound of `U'`. -/
theorem abs_deriv_logMeanExp_comp_add_le [IsProbabilityMeasure μ] (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hZ : AEMeasurable Z μ) {x : ℝ}
    (h0 : t = 0 → Integrable (fun ω => U (x + Z ω)) μ)
    (hi : Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    |deriv (fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) x| ≤ D := by
  rw [(hasDerivAt_logMeanExp_comp_add hU hD hZ h0 hi).deriv]
  exact abs_integral_tilted_le_of_forall_abs_le ((abs_nonneg _).trans (hD 0)) fun ω => hD _

/-- **The second derivative in the starting point:** the mean of a function `A` with a bounded
derivative under the measure tilted by `t U(x + Z)` has the derivative
`⟨A'⟩_x + t (⟨U' A⟩_x - ⟨U'⟩_x ⟨A⟩_x)`. For `A = U'` this is the second derivative of the
log-mean-exponential. -/
theorem hasDerivAt_integral_tilted_comp_add [IsProbabilityMeasure μ] (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) {A : ℝ → ℝ} (hA : Differentiable ℝ A) {C C' : ℝ}
    (hC : ∀ x, |A x| ≤ C) (hC' : ∀ x, |deriv A x| ≤ C') (hZ : AEMeasurable Z μ) {x : ℝ}
    (hi : Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    HasDerivAt (fun x => ∫ ω, A (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω))
      ((∫ ω, deriv A (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)) +
        t * ((∫ ω, deriv U (x + Z ω) * A (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)) -
          (∫ ω, deriv U (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)) *
            ∫ ω, A (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω))) x := by
  have hd {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
      HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f x)) x := (hf x).hasDerivAt
  have hn {c a : ℝ} (h : |a| ≤ c) : ‖ContinuousLinearMap.toSpanSingleton ℝ a‖ ≤ c :=
    (ContinuousLinearMap.norm_toSpanSingleton a).trans_le h
  have hs (a b : ℝ) : (ContinuousLinearMap.toSpanSingleton ℝ a).smulRight b =
      ContinuousLinearMap.toSpanSingleton ℝ (a * b) := by ext; simp
  have h := hasFDerivAt_integral_tilted_comp_add (hd hU)
    (stronglyMeasurable_toSpanSingleton_deriv U) (fun x => hn (hD x)) (hd hA)
    (stronglyMeasurable_toSpanSingleton_deriv A) hC (fun x => hn (hC' x)) hZ hi
  simp only [hs, integral_toSpanSingleton] at h
  exact h.hasDerivAt.congr_deriv (by simp)

/-- **The operator `U ↦ U'' + t U' ^ 2` commutes with the step:** if `W` is the log-mean-exponential
of `U` over noise, then `W'' + t W' ^ 2 = ⟨U'' + t U' ^ 2⟩_x`. -/
theorem deriv_deriv_logMeanExp_comp_add [IsProbabilityMeasure μ] (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hU' : Differentiable ℝ (deriv U)) {D₂ : ℝ}
    (hD₂ : ∀ x, |deriv (deriv U) x| ≤ D₂) (hZ : AEMeasurable Z μ)
    (h0 : t = 0 → ∀ x, Integrable (fun ω => U (x + Z ω)) μ)
    (hi : ∀ x, Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) (x : ℝ) :
    deriv (deriv fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) x +
        t * deriv (fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) x ^ 2 =
      ∫ ω, (deriv (deriv U) (x + Z ω) + t * deriv U (x + Z ω) ^ 2)
        ∂μ.tilted fun ω => t * U (x + Z ω) := by
  have e : (deriv fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) =
      fun x => ∫ ω, deriv U (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω) := funext fun x =>
    (hasDerivAt_logMeanExp_comp_add hU hD hZ (h0 · x) (hi x)).deriv
  rw [e, (hasDerivAt_integral_tilted_comp_add hU hD hU' hD hD₂ hZ (hi x)).deriv]
  have := isProbabilityMeasure_tilted (hi x)
  have hZ' : AEMeasurable Z (μ.tilted fun ω => t * U (x + Z ω)) :=
    hZ.mono_ac (tilted_absolutelyContinuous _ _)
  have h1 : Integrable (fun ω => deriv (deriv U) (x + Z ω)) (μ.tilted fun ω => t * U (x + Z ω)) :=
    .of_bound ((measurable_deriv _).comp_aemeasurable (hZ'.const_add x)).aestronglyMeasurable _
      (ae_of_all _ fun _ => hD₂ _)
  have h2 : Integrable (fun ω => deriv U (x + Z ω) ^ 2) (μ.tilted fun ω => t * U (x + Z ω)) :=
    .of_bound (((measurable_deriv _).comp_aemeasurable
      (hZ'.const_add x)).pow_const 2).aestronglyMeasurable (D ^ 2) (ae_of_all _ fun _ => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hD _) 2)
  rw [integral_add h1 (h2.const_mul t), integral_const_mul]
  simp only [← pow_two]
  ring

/-- **The second derivative of a log-mean-exponential over noise is bounded** by
`D₂ + 2 |t| D ^ 2` if `|U'| ≤ D` and `|U''| ≤ D₂`. -/
theorem abs_deriv_deriv_logMeanExp_comp_add_le [IsProbabilityMeasure μ] (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hU' : Differentiable ℝ (deriv U)) {D₂ : ℝ}
    (hD₂ : ∀ x, |deriv (deriv U) x| ≤ D₂) (hZ : AEMeasurable Z μ)
    (h0 : t = 0 → ∀ x, Integrable (fun ω => U (x + Z ω)) μ)
    (hi : ∀ x, Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    Differentiable ℝ (deriv fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) ∧
      ∀ x, |deriv (deriv fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) x| ≤
        D₂ + 2 * |t| * D ^ 2 := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have e : (deriv fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) =
      fun x => ∫ ω, deriv U (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω) := funext fun x =>
    (hasDerivAt_logMeanExp_comp_add hU hD hZ (h0 · x) (hi x)).deriv
  have h := fun x => hasDerivAt_integral_tilted_comp_add hU hD hU' hD hD₂ hZ (hi x)
  rw [e]
  refine ⟨fun x => (h x).differentiableAt, fun x => ?_⟩
  set ρ := μ.tilted fun ω => t * U (x + Z ω)
  have h1 : |∫ ω, deriv (deriv U) (x + Z ω) ∂ρ| ≤ D₂ :=
    abs_integral_tilted_le_of_forall_abs_le ((abs_nonneg _).trans (hD₂ 0)) fun ω => hD₂ _
  have h2 : |∫ ω, deriv U (x + Z ω) ∂ρ| ≤ D :=
    abs_integral_tilted_le_of_forall_abs_le hD0 fun ω => hD _
  have h3 : |∫ ω, deriv U (x + Z ω) * deriv U (x + Z ω) ∂ρ| ≤ D * D :=
    abs_integral_tilted_le_of_forall_abs_le (mul_nonneg hD0 hD0) fun ω =>
      abs_mul_le_mul_of_abs_le (hD _) (hD _)
  rw [(h x).deriv]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  calc _ ≤ |t| * (D * D + D * D) := by
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h3 ?_)) (abs_nonneg t)
        exact abs_mul_le_mul_of_abs_le h2 h2
    _ = 2 * |t| * D ^ 2 := by ring

end Derivatives

end ProbabilityTheory
