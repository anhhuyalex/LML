/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian

/-!
# The derivatives of the logarithm of a partition function with linear energies

For a probability measure `ρ` and bounded linear forms `v ω`, the function
`x ↦ log ∫ exp (v ω x) ∂ρ` has bounded derivatives of the first and second order, and its second
derivative is Lipschitz. The first derivative is the Gibbs mean of `v`, and the second one is the
Gibbs covariance.

## Main results

* `ProbabilityTheory.exists_hasLipschitzHessian_log_integral_exp_clm`
* `ProbabilityTheory.fderiv_log_integral_exp_clm`
* `ProbabilityTheory.fderiv_fderiv_log_integral_exp_clm`
* `ProbabilityTheory.fderiv_fderiv_log_integral_exp_clm_self_nonneg`: convexity.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {v : Ω → E →L[ℝ] ℝ} {D : ℝ≥0}
  (hv : AEStronglyMeasurable v ρ) (hD : ∀ ω, ‖v ω‖ ≤ D)

omit [IsProbabilityMeasure ρ] in
include hv in
private theorem aestronglyMeasurable_apply (x : E) : AEStronglyMeasurable (fun ω => v ω x) ρ :=
  (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_aestronglyMeasurable hv

include hv hD in
/-- The Gibbs weight of a bounded linear energy is integrable. -/
theorem integrable_exp_clm_apply (x : E) : Integrable (fun ω => Real.exp (v ω x)) ρ :=
  .of_bound (aestronglyMeasurable_apply hv x).aemeasurable.exp.aestronglyMeasurable
    (Real.exp (D * ‖x‖)) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (le_abs_self _).trans (ContinuousLinearMap.le_of_opNorm_le _ (hD ω) x))

private theorem fderiv_clm (l : E →L[ℝ] ℝ) : fderiv ℝ (fun x => l x) = fun _ => l :=
  funext fun _ => l.fderiv

private theorem fderiv_fderiv_clm (l : E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ fun x => l x) x = 0 := by
  rw [fderiv_clm, fderiv_fun_const]

omit [IsProbabilityMeasure ρ] in
private theorem log_integral_exp_eq_logMeanExp : (fun x => Real.log (∫ ω, Real.exp (v ω x) ∂ρ)) =
    fun x => logMeanExp (fun ω => v ω x) ρ 1 := by
  funext x
  exact (logMeanExp_one _ _).symm

include hD in
omit [MeasurableSpace Ω] in
private theorem hasLipschitzHessian_clm (ω : Ω) : HasLipschitzHessian D 0 0 fun x => v ω x := by
  simpa using HasLipschitzHessian.const_add_clm 0 (v ω) (hD ω)

include hv hD

/-- **The logarithm of a partition function with bounded linear energies** has a bounded first and a
bounded and Lipschitz second derivative. -/
theorem exists_hasLipschitzHessian_log_integral_exp_clm : ∃ D₂ K,
    HasLipschitzHessian D D₂ K fun x => Real.log (∫ ω, Real.exp (v ω x) ∂ρ) := by
  rw [log_integral_exp_eq_logMeanExp]
  exact hasLipschitzHessian_logMeanExp (hasLipschitzHessian_clm hD)
    (aestronglyMeasurable_apply hv) (fun x => by simpa only [fderiv_clm] using hv)
    (fun h => absurd h one_ne_zero)
    (fun x => by simpa only [one_mul] using integrable_exp_clm_apply hv hD x)
    fun x => by simpa only [fderiv_fderiv_clm] using aestronglyMeasurable_const

/-- **The first derivative is the Gibbs mean of the energies.** -/
theorem fderiv_log_integral_exp_clm (x u : E) :
    fderiv ℝ (fun x => Real.log (∫ ω, Real.exp (v ω x) ∂ρ)) x u =
      ∫ ω, v ω u ∂ρ.tilted fun ω => v ω x := by
  have := isProbabilityMeasure_tilted (integrable_exp_clm_apply hv hD x)
  rw [log_integral_exp_eq_logMeanExp, fderiv_logMeanExp_of_hasLipschitzHessian
    (hasLipschitzHessian_clm hD) (aestronglyMeasurable_apply hv)
    (fun x => by simpa only [fderiv_clm] using hv) (fun h => absurd h one_ne_zero)
    (fun x => by simpa only [one_mul] using integrable_exp_clm_apply hv hD x)]
  simp only [fderiv_clm, one_mul]
  exact ContinuousLinearMap.integral_apply
    (.of_bound (hv.mono_ac (tilted_absolutelyContinuous _ _)) D (ae_of_all _ hD)) u

/-- **The second derivative is the Gibbs covariance of the energies.** -/
theorem fderiv_fderiv_log_integral_exp_clm (x u w : E) :
    fderiv ℝ (fderiv ℝ fun x => Real.log (∫ ω, Real.exp (v ω x) ∂ρ)) x u w =
      (∫ ω, v ω u * v ω w ∂ρ.tilted fun ω => v ω x) -
        (∫ ω, v ω u ∂ρ.tilted fun ω => v ω x) * ∫ ω, v ω w ∂ρ.tilted fun ω => v ω x := by
  rw [log_integral_exp_eq_logMeanExp, fderiv_fderiv_logMeanExp_of_hasLipschitzHessian
    (hasLipschitzHessian_clm hD) (aestronglyMeasurable_apply hv)
    (fun x => by simpa only [fderiv_clm] using hv) (fun h => absurd h one_ne_zero)
    (fun x => by simpa only [one_mul] using integrable_exp_clm_apply hv hD x)
    fun x => by simpa only [fderiv_fderiv_clm] using aestronglyMeasurable_const]
  simp [fderiv_clm]

/-- The logarithm of a partition function with linear energies is convex: its second derivative is
the Gibbs variance of the energies. -/
theorem fderiv_fderiv_log_integral_exp_clm_self_nonneg (x u : E) :
    0 ≤ fderiv ℝ (fderiv ℝ fun x => Real.log (∫ ω, Real.exp (v ω x) ∂ρ)) x u u := by
  have := isProbabilityMeasure_tilted (integrable_exp_clm_apply hv hD x)
  have h : MemLp (fun ω => v ω u) 2 (ρ.tilted fun ω => v ω x) :=
    .of_bound ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_aestronglyMeasurable
      (hv.mono_ac (tilted_absolutelyContinuous _ _))) (D * ‖u‖)
      (ae_of_all _ fun ω => ContinuousLinearMap.le_of_opNorm_le _ (hD ω) u)
  have h' := variance_nonneg (fun ω => v ω u) (ρ.tilted fun ω => v ω x)
  rw [variance_eq_sub h] at h'
  simp only [fderiv_fderiv_log_integral_exp_clm hv hD, ← pow_two]
  exact h'

end ProbabilityTheory
