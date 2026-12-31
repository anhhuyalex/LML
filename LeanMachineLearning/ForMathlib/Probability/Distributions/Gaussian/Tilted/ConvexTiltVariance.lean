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
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The variance of a Lipschitz function under a convex tilt of a Gaussian measure

Tilting a standard Gaussian measure by `exp W` with a convex function `W` can only increase
variances. For a Lipschitz function `g` the variance is at least the squared norm of the mean of the
derivative of `g`, as for the Gaussian measure itself.

## Main results

* `ProbabilityTheory.integrable_exp_mul_norm_tilted_of_lipschitzWith`: a tilt by a Lipschitz
  function keeps the exponential moments of the norm.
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
  exact hg.memLp_comp_of_isFiniteMeasure ((memLp_norm_iff aestronglyMeasurable_id).1 hn)

end Moments

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **The variance under a convex tilt of a Gaussian measure:** let `W` have a bounded first and a
bounded and Lipschitz second derivative, with `W'' ≥ 0`, and let `g` be a differentiable Lipschitz
function. For the standard Gaussian measure tilted by `W`, the squared norm of the mean of the
derivative of `g` is at most the variance of `g`. For `W = 0` this is the lower bound of Cacoullos
for the Gaussian variance. -/
theorem sq_norm_integral_fderiv_tilted_stdGaussian_le_variance {W g : F → ℝ} {D D₂ K C : ℝ≥0}
    (hW : HasLipschitzHessian D D₂ K W) (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ W) x v v)
    (hg : Differentiable ℝ g) (hgC : LipschitzWith C g) :
    ‖∫ x, fderiv ℝ g x ∂(stdGaussian F).tilted W‖ ^ 2 ≤ Var[g; (stdGaussian F).tilted W] := by
  have hexp (r : ℝ) : Integrable (fun z => Real.exp (r * ‖z‖)) (stdGaussian F) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian F)).integrable_exp_mul_norm r
  have hexp' := integrable_exp_mul_norm_tilted_of_lipschitzWith hexp hW.lipschitzWith_self
  have hZ : Integrable (fun z => Real.exp (W z)) (stdGaussian F) := by
    simpa using hW.lipschitzWith_self.integrable_exp_mul_comp_add (t := 1) (hexp _)
      aestronglyMeasurable_id 0
  have := isProbabilityMeasure_tilted hZ
  have e : (stdGaussian F).tilted W = volume.tilted (-fun x : F => ‖x‖ ^ 2 / 2 - W x) := by
    rw [tilted_stdGaussian_eq_tilted_volume]
    congr 1
    ext x
    simp
  obtain ⟨I, hI⟩ : ∃ I : F →L[ℝ] F →L[ℝ] ℝ, ∀ x v, I x v = inner ℝ x v :=
    ⟨innerSL ℝ, fun _ _ => rfl⟩
  have h1 (x : F) : HasFDerivAt (fun x : F => ‖x‖ ^ 2 / 2 - W x) (I x - fderiv ℝ W x) x := by
    refine .sub ?_ (hW.differentiable x).hasFDerivAt
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
    ext v
    simp [hI]
  have h2 (x : F) : HasFDerivAt (fun x : F => I x - fderiv ℝ W x)
      (I - fderiv ℝ (fderiv ℝ W) x) x :=
    I.hasFDerivAt.sub (hW.differentiable_fderiv x).hasFDerivAt
  have hWv (v : F) : LipschitzWith (‖I.flip v‖₊ + D₂ * ‖v‖₊) fun x => (I x - fderiv ℝ W x) v :=
    (I.flip v).lipschitzWith.sub (hW.lipschitzWith_fderiv_apply v)
  have hm : Measurable fun x => fderiv ℝ g x := measurable_fderiv ℝ g
  have h := sq_norm_integral_fderiv_le_mul_variance (μ₀ := (volume : Measure F)) (c := 1)
    (g := g) h1 h2 (fun x => (hg x).hasFDerivAt)
  rw [← e, one_mul] at h
  refine h ?_ (hgC.memLp_of_integrable_exp_mul_norm hexp' 2)
    (fun v => (hWv v).memLp_of_integrable_exp_mul_norm hexp' 2)
    (.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x => norm_fderiv_le_of_lipschitz ℝ hgC))
    (fun v => ?_) zero_le_one fun x v => ?_
  · by_contra hn
    refine IsProbabilityMeasure.ne_zero ((stdGaussian F).tilted W) ?_
    rw [e]
    exact tilted_of_not_integrable hn
  · exact (integrable_const (I v v)).sub (.of_bound
      (hW.continuous_fderiv_fderiv_apply v v).aestronglyMeasurable (D₂ * ‖v‖ * ‖v‖)
      (ae_of_all _ fun x => hW.norm_fderiv_fderiv_apply_le x v v))
  · simpa [hI] using hpos x v

end ProbabilityTheory
