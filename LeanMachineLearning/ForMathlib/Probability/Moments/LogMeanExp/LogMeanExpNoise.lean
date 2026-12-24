/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic

/-!
# The log-mean-exponential of a function of a noisy point

Let `Z` be a random variable (the noise) and `t` a weight. This file studies the operator that
replaces a function `U` by `x ↦ logMeanExp (U (x + Z)) μ t`, that is, by
`x ↦ t⁻¹ log 𝔼 exp (t U(x + Z))`, or by `x ↦ 𝔼 U(x + Z)` if `t = 0`. No property of the law of `Z`
is used, except that the means are finite. The tilted law at `x` is the law with the density
`exp (t U(x + Z))`, up to normalization; write `⟨·⟩_x` for its mean.

## Main declarations

* `ProbabilityTheory.lipschitzWith_logMeanExp_comp_add`: the operator preserves Lipschitz constants.
* `ProbabilityTheory.hasDerivAt_logMeanExp_comp_add`: the derivative is `⟨U'(x + Z)⟩_x`.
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

section Derivatives

variable {U : ℝ → ℝ} {D : ℝ} {Z : Ω → ℝ}

/-- Moving the starting point by at most `1` multiplies the density by at most `exp (|t| D)`. -/
private theorem exp_mul_comp_add_le (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D) (t : ℝ)
    {x y : ℝ} (hy : y ∈ Metric.ball x 1) (z : ℝ) :
    Real.exp (t * U (y + z)) ≤ Real.exp (|t| * D) * Real.exp (t * U (x + z)) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have h1 : |U (y + z) - U (x + z)| ≤ D := by
    refine (norm_sub_le_mul_norm_sub_of_norm_deriv_le hU hD _ _).trans
      (mul_le_of_le_one_right hD0 ?_)
    rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hy).le
  rw [← Real.exp_add, Real.exp_le_exp]
  have h2 : t * (U (y + z) - U (x + z)) ≤ |t| * D := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t))
  linarith

/-- **The derivative in the starting point** (the first identity in (3.2) of the perceptron paper,
for noise with any law): the derivative of `x ↦ logMeanExp (U (x + Z))` is the mean of `U' (x + Z)`
under the measure tilted by `t U(x + Z)`. -/
theorem hasDerivAt_logMeanExp_comp_add [IsProbabilityMeasure μ] (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hZ : AEMeasurable Z μ) {x : ℝ}
    (h0 : t = 0 → Integrable (fun ω => U (x + Z ω)) μ)
    (hi : Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ) :
    HasDerivAt (fun x => logMeanExp (fun ω => U (x + Z ω)) μ t)
      (∫ ω, deriv U (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω)) x :=
  hasDerivAt_logMeanExp_of_dominated (X' := fun x ω => deriv U (x + Z ω))
    (b := fun ω => D * (Real.exp (|t| * D) * Real.exp (t * U (x + Z ω))))
    (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun y => (hU.continuous.measurable.comp_aemeasurable
      (hZ.const_add y)).aestronglyMeasurable) h0 hi
    ((measurable_deriv U).comp_aemeasurable (hZ.const_add x)).aestronglyMeasurable
    ((hi.const_mul _).const_mul D)
    (ae_of_all _ fun _ _ hy => mul_le_mul (hD _) (exp_mul_comp_add_le hU hD t hy _)
      (Real.exp_pos _).le ((abs_nonneg _).trans (hD 0)))
    (ae_of_all _ fun ω y _ => (hU _).hasDerivAt.comp_add_const y (Z ω))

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
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hm : ∀ {f : ℝ → ℝ}, Measurable f → ∀ y, AEStronglyMeasurable (fun ω => f (y + Z ω)) μ :=
    fun hf y => (hf.comp_aemeasurable (hZ.const_add y)).aestronglyMeasurable
  have he : ∀ y, AEStronglyMeasurable (fun ω => Real.exp (t * U (y + Z ω))) μ := fun y =>
    Real.continuous_exp.comp_aestronglyMeasurable ((hm hU.continuous.measurable y).const_mul t)
  have h := hasDerivAt_integral_tilted_moving_smul (e := fun y ω => t * U (y + Z ω))
    (e' := fun y ω => t * deriv U (y + Z ω)) (F := fun y ω => A (y + Z ω))
    (F' := fun y ω => deriv A (y + Z ω)) (C := C)
    (b := fun ω => |t| * D * (Real.exp (|t| * D) * Real.exp (t * U (x + Z ω))))
    (b₂ := fun ω => C' * (Real.exp (|t| * D) * Real.exp (t * U (x + Z ω))))
    (Metric.ball_mem_nhds x one_pos) (.of_forall he) hi
    (((hm (measurable_deriv U) x).const_mul t).mul (he x)) ((hi.const_mul _).const_mul _)
    (ae_of_all _ fun ω y hy => by
      rw [abs_mul, abs_mul, Real.abs_exp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (abs_nonneg t))
        (exp_mul_comp_add_le hU hD t hy _) (Real.exp_pos _).le (by positivity))
    (ae_of_all _ fun ω y _ => ((hU _).hasDerivAt.comp_add_const y (Z ω)).const_mul t)
    (.of_forall fun y => hm hA.continuous.measurable y) (hm (measurable_deriv A) x)
    (ae_of_all _ fun ω y _ => hC _) ((hi.const_mul _).const_mul _)
    (ae_of_all _ fun ω y hy => mul_le_mul (hC' _) (exp_mul_comp_add_le hU hD t hy _)
      (Real.exp_pos _).le ((abs_nonneg _).trans (hC' 0)))
    (ae_of_all _ fun ω y _ => (hA _).hasDerivAt.comp_add_const y (Z ω))
  refine h.congr_deriv ?_
  simp only [smul_eq_mul, mul_assoc, integral_const_mul]
  ring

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
    abs_integral_tilted_le_of_forall_abs_le (mul_nonneg hD0 hD0) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hD _) (hD _) (abs_nonneg _) hD0
  rw [(h x).deriv]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  calc _ ≤ |t| * (D * D + D * D) := by
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h3 ?_)) (abs_nonneg t)
        rw [abs_mul]; exact mul_le_mul h2 h2 (abs_nonneg _) hD0
    _ = 2 * |t| * D ^ 2 := by ring

end Derivatives

end ProbabilityTheory
