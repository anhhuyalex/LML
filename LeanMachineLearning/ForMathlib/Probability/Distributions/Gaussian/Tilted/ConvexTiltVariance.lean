/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.TiltedIntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The variance of a Lipschitz function under a convex tilt of a Gaussian measure

Tilting a standard Gaussian measure by `exp W` with a convex function `W` can only increase
variances. For a Lipschitz function `g` the variance is at least the squared norm of the mean of the
derivative of `g`, as for the Gaussian measure itself.

## Main results

* `ProbabilityTheory.integrable_exp_mul_norm_tilted_of_lipschitzWith`: a tilt by a Lipschitz
  function keeps the exponential moments of the norm.
* `ProbabilityTheory.sq_integral_fderiv_tilted_stdGaussian_le`: the inequality of Cramér and Rao for
  a tilt by any function with bounded and Lipschitz first derivative.
* `ProbabilityTheory.sq_norm_integral_fderiv_tilted_stdGaussian_le_variance`: the lower bound for
  the variance.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

section Moments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E}

/-- If the norm has exponential moments of every order, then it has them also after a tilt by a
Lipschitz function. -/
theorem integrable_exp_mul_norm_tilted_of_lipschitzWith
    (hexp : ∀ r, Integrable (fun z => Real.exp (r * ‖z‖)) μ) {W : E → ℝ} {D : ℝ≥0}
    (hW : LipschitzWith D W) (r : ℝ) :
    Integrable (fun z => Real.exp (r * ‖z‖)) (μ.tilted W) := by
  have h0 := hW.integrable_exp_mul_comp_add (t := 1) (hexp _) aestronglyMeasurable_id 0
  rw [integrable_tilted_iff (by simpa using h0)]
  have hr : LipschitzWith (D + ‖r‖₊) fun z => W z + r * ‖z‖ := by
    refine hW.add (.of_dist_le_mul fun x y => ?_)
    rw [Real.dist_eq, ← mul_sub, abs_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (abs_nonneg r)
  simpa [Real.exp_add] using
    hr.integrable_exp_mul_comp_add (t := 1) (hexp _) aestronglyMeasurable_id 0

/-- If the norm has exponential moments of every order, then a Lipschitz function is in `Lᵖ` for
every finite `p`. -/
theorem _root_.LipschitzWith.memLp_of_integrable_exp_mul_norm {F : Type*} [NormedAddCommGroup F]
    [IsFiniteMeasure μ] (hexp : ∀ r, Integrable (fun z => Real.exp (r * ‖z‖)) μ) {g : E → F}
    {D : ℝ≥0} (hg : LipschitzWith D g) (p : ℝ≥0) : MemLp g p μ := by
  have hn : MemLp (fun z : E => ‖z‖) p μ := memLp_of_mem_interior_integrableExpSet
    (by rw [show integrableExpSet (fun z : E => ‖z‖) μ = Set.univ from
      Set.eq_univ_of_forall hexp, interior_univ]; trivial) p
  exact hg.comp_memLp_of_isFiniteMeasure ((memLp_norm_iff aestronglyMeasurable_id).1 hn)

end Moments

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private theorem integrable_exp_mul_norm_stdGaussian (r : ℝ) :
    Integrable (fun z => Real.exp (r * ‖z‖)) (stdGaussian F) :=
  (IsGaussian.hasGaussianLaw_id (μ := stdGaussian F)).integrable_exp_mul_norm r

private theorem isProbabilityMeasure_tilted_stdGaussian {W : F → ℝ} {D : ℝ≥0}
    (hW : LipschitzWith D W) : IsProbabilityMeasure ((stdGaussian F).tilted W) := by
  have h := hW.integrable_exp_mul_comp_add (t := 1) (integrable_exp_mul_norm_stdGaussian _)
    aestronglyMeasurable_id 0
  exact isProbabilityMeasure_tilted (by simpa using h)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The score of the tilted Gaussian measure in the direction `v`. -/
private theorem score_facts {W : F → ℝ} {D D₂ K : ℝ≥0} (hW : HasLipschitzHessian D D₂ K W) (v : F) :
    (∀ x, HasLineDerivAt ℝ (fun x : F => ‖x‖ ^ 2 / 2 - W x) (inner ℝ v x - fderiv ℝ W x v) x v) ∧
      (∀ x, HasLineDerivAt ℝ (fun x => inner ℝ v x - fderiv ℝ W x v)
        (‖v‖ ^ 2 - fderiv ℝ (fderiv ℝ W) x v v) x v) ∧
      LipschitzWith (‖innerSL ℝ v‖₊ + D₂ * ‖v‖₊) fun x => inner ℝ v x - fderiv ℝ W x v := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · have h : HasFDerivAt (fun x : F => ‖x‖ ^ 2 / 2) (innerSL ℝ x) x := by
      refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v
      simp
    simpa [real_inner_comm v x] using (h.fun_sub (hW.differentiable x).hasFDerivAt).hasLineDerivAt v
  · have h : HasFDerivAt (fun x => fderiv ℝ W x v) ((fderiv ℝ (fderiv ℝ W) x).flip v) x := by
      simpa using (hW.differentiable_fderiv x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    simpa using ((innerSL ℝ v : F →L[ℝ] ℝ).hasFDerivAt.fun_sub h).hasLineDerivAt v
  · exact (innerSL ℝ v : F →L[ℝ] ℝ).lipschitzWith.sub (hW.lipschitzWith_fderiv_apply v)

/-- **The inequality of Cramér and Rao for a tilted Gaussian measure:** let `W` have a bounded
first and a bounded and Lipschitz second derivative, and let `g` be a differentiable Lipschitz
function. For the standard Gaussian measure tilted by `W` and every direction `v`,
`(∫ g' v)² ≤ (‖v‖² - ∫ W'' v v) * Var g`. -/
theorem sq_integral_fderiv_tilted_stdGaussian_le {W g : F → ℝ} {D D₂ K C : ℝ≥0}
    (hW : HasLipschitzHessian D D₂ K W) (hg : Differentiable ℝ g) (hgC : LipschitzWith C g)
    (v : F) : (∫ x, fderiv ℝ g x v ∂(stdGaussian F).tilted W) ^ 2 ≤
      (‖v‖ ^ 2 - ∫ x, fderiv ℝ (fderiv ℝ W) x v v ∂(stdGaussian F).tilted W) *
        Var[g; (stdGaussian F).tilted W] := by
  have hexp' := integrable_exp_mul_norm_tilted_of_lipschitzWith
    (integrable_exp_mul_norm_stdGaussian (F := F)) hW.lipschitzWith_self
  have := isProbabilityMeasure_tilted_stdGaussian hW.lipschitzWith_self
  have e : (stdGaussian F).tilted W = volume.tilted (-fun x : F => ‖x‖ ^ 2 / 2 - W x) := by
    rw [tilted_stdGaussian_eq_tilted_volume]
    congr 1
    ext x
    simp
  obtain ⟨h1, h2, hS⟩ := score_facts hW v
  have hi2 : Integrable (fun x => fderiv ℝ (fderiv ℝ W) x v v) ((stdGaussian F).tilted W) :=
    .of_bound (hW.continuous_fderiv_fderiv_apply v v).aestronglyMeasurable _
      (ae_of_all _ (hW.norm_fderiv_fderiv_apply_le · v v))
  have hi3 : Integrable (fun x => fderiv ℝ g x v) ((stdGaussian F).tilted W) :=
    .of_bound (measurable_fderiv_apply_const ℝ g v).aestronglyMeasurable (C * ‖v‖)
      (ae_of_all _ fun x => (fderiv ℝ g x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hgC) v)
  have h := sq_integral_lineDeriv_le_variance_mul_integral_lineDeriv (μ₀ := (volume : Measure F))
    (v := v) (g := g) h1 h2 fun x => (hg x).hasFDerivAt.hasLineDerivAt v
  rw [← e] at h
  refine (h ?_ (hgC.memLp_of_integrable_exp_mul_norm hexp' 2)
    (hS.memLp_of_integrable_exp_mul_norm hexp' 2) hi3 ((integrable_const _).sub hi2)).trans_eq ?_
  · by_contra hn
    refine IsProbabilityMeasure.ne_zero ((stdGaussian F).tilted W) ?_
    rw [e]
    exact tilted_of_not_integrable hn
  · rw [integral_sub (integrable_const _) hi2, mul_comm]
    simp

/-- **The variance under a convex tilt of a Gaussian measure:** if `W'' ≥ 0`, then the squared norm
of the mean of the derivative of `g` is at most the variance of `g`, for the standard Gaussian
measure tilted by `W`. For `W = 0` this is the lower bound of Cacoullos for the Gaussian variance.
-/
theorem sq_norm_integral_fderiv_tilted_stdGaussian_le_variance {W g : F → ℝ} {D D₂ K C : ℝ≥0}
    (hW : HasLipschitzHessian D D₂ K W) (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ W) x v v)
    (hg : Differentiable ℝ g) (hgC : LipschitzWith C g) :
    ‖∫ x, fderiv ℝ g x ∂(stdGaussian F).tilted W‖ ^ 2 ≤ Var[g; (stdGaussian F).tilted W] := by
  refine (Real.le_sqrt (norm_nonneg _) (variance_nonneg _ _)).1
    (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_)
  have := isProbabilityMeasure_tilted_stdGaussian hW.lipschitzWith_self
  have hi : Integrable (fderiv ℝ g) ((stdGaussian F).tilted W) :=
    .of_bound (measurable_fderiv ℝ g).aestronglyMeasurable C
      (ae_of_all _ fun x => norm_fderiv_le_of_lipschitz ℝ hgC)
  rw [Real.norm_eq_abs, ContinuousLinearMap.integral_apply hi]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), mul_comm]
  refine (sq_integral_fderiv_tilted_stdGaussian_le hW hg hgC v).trans
    (mul_le_mul_of_nonneg_right ?_ (variance_nonneg _ _))
  exact sub_le_self _ (integral_nonneg fun x => hpos x v)

end ProbabilityTheory
