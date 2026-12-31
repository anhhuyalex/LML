/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMartingale
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.ConvexTiltVariance

/-!
# The response budget of a tilted chain with Gaussian steps

Let `V 0, …, V n` be a recursion of Parisi type with Gaussian steps `L i z`, where `z` is a standard
Gaussian vector and `L i` is a linear map. If `V n` is convex, then the derivatives of the level
averages of `V n'` are controlled by the variances of the steps. These variances have a bounded sum,
because the level averages form a bounded martingale.

This is the finite form of the response budget of Marinari, Mourrat and Parisi (Lemma 3.2 of "The
Edwards–Anderson model in large dimension"), where the levels form a continuum and the identity
follows from Itô's isometry. With finitely many levels it is an inequality.

## Main results

* `HasLipschitzHessian.sq_norm_integral_fderiv_fderiv_comp_le_variance`: the bound for one step.
* `ProbabilityTheory.sum_integral_sq_norm_response_le`: the response budget.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- **The response at one Gaussian step:** let `U` be convex with a bounded first and a bounded and
Lipschitz second derivative, let `t ≥ 0`, and let `z` be a standard Gaussian vector whose law is
tilted by `t U(x + L z)`. The mean of the linear form `v ↦ U''(x + L z)(u, L v)` has a squared norm
of at most the variance of `U'(x + L z) u`. -/
theorem HasLipschitzHessian.sq_norm_integral_fderiv_fderiv_comp_le_variance {D D₂ K : ℝ≥0}
    {U : E → ℝ} (hU : HasLipschitzHessian D D₂ K U)
    (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ U) x v v) {t : ℝ} (ht : 0 ≤ t) (x u : E)
    (L : F →L[ℝ] E) :
    ‖∫ z, (fderiv ℝ (fderiv ℝ U) (x + L z) u).comp L
        ∂(stdGaussian F).tilted fun z => t * U (x + L z)‖ ^ 2 ≤
      Var[fun z => fderiv ℝ U (x + L z) u;
        (stdGaussian F).tilted fun z => t * U (x + L z)] := by
  have hg (z : F) := hU.hasFDerivAt_fderiv_apply_comp_add_clm x u L z
  have hL : LipschitzWith (D₂ * ‖u‖₊ * ‖L‖₊) fun z => fderiv ℝ U (x + L z) u := by
    simpa [Function.comp_def] using (hU.lipschitzWith_fderiv_apply u).comp
      ((LipschitzWith.const x).add L.lipschitzWith)
  have h := ProbabilityTheory.sq_norm_integral_fderiv_tilted_stdGaussian_le_variance
    ((hU.comp_add_clm x L).const_mul t) (fun z v => ?_)
    (fun z => (hg z).differentiableAt) hL
  · simpa only [(hg _).fderiv] using h
  · rw [(hU.comp_add_clm x L).fderiv_fderiv_const_mul, hU.fderiv_fderiv_comp_add_clm]
    simpa using mul_nonneg ht (hpos _ _)

namespace ProbabilityTheory

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
  {L : Fin n → F →L[ℝ] E} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {D : ℝ≥0}
  (hV : ∀ (i : Fin n) x,
    V i x = logMeanExp (fun z => V (i + 1) (x + L i z)) (stdGaussian F) (ζ i))
  (hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A Gaussian step has exponential moments of every order. -/
theorem integrable_exp_mul_norm_clm_stdGaussian (L : F →L[ℝ] E) (r : ℝ) :
    Integrable (fun z => Real.exp (r * ‖L z‖)) (stdGaussian F) := by
  have hL : LipschitzWith (1 * ‖L‖₊) fun z => ‖L z‖ := lipschitzWith_one_norm.comp L.lipschitzWith
  simpa using hL.integrable_exp_mul_comp_add (HasGaussianLaw.integrable_exp_mul_norm
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian F)) _) aestronglyMeasurable_id 0

include hV hn in
/-- **The response budget.** Let `V 0, …, V n` be a recursion of Parisi type with Gaussian steps
`L i z` and weights `ζ i ≥ 0`, where `V n` is convex with a derivative of norm at most `D` and a
bounded and Lipschitz second derivative. Let `R i` be the mean over the step `i` of the linear form
`v ↦ V (i + 1)''(u, L i v)`. Then `∑ i, 𝔼 ‖R i‖² ≤ 𝔼 (V n' u)² - (V 0'(0) u)²`. -/
theorem sum_integral_sq_norm_response_le (hζ : ∀ i < n, 0 ≤ ζ i)
    (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x v v) (u : E) :
    ∑ i : Fin n, ∫ y, ‖∫ z, (fderiv ℝ (fderiv ℝ (V (i + 1)))
            (tiltedChainPosition (fun i => L i) i y + L i z) u).comp (L i)
          ∂(stdGaussian F).tilted
            fun z => ζ i * V (i + 1) (tiltedChainPosition (fun i => L i) i y + L i z)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n => stdGaussian F).tilted
          (tiltedChainLogDensity (fun i => L i) ζ V n) ≤
      ∫ y, fderiv ℝ (V n) (tiltedChainPosition (fun i => L i) n y) u ^ 2
          ∂(Measure.pi fun _ : Fin n => stdGaussian F).tilted
            (tiltedChainLogDensity (fun i => L i) ζ V n) - fderiv ℝ (V 0) 0 u ^ 2 := by
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  have hreg {j : ℕ} (hj : j ≤ n) := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
  have hVm (j : ℕ) (hj : j ≤ n) : Measurable (V j) := by
    obtain ⟨D₂, K, h⟩ := hreg hj
    exact h.differentiable.continuous.measurable
  have hm (j : ℕ) (hj : j ≤ n) : Measurable fun x => fderiv ℝ (V j) x u := by
    obtain ⟨D₂, K, h⟩ := hreg hj
    exact (h.lipschitzWith_fderiv_apply u).continuous.measurable
  have hb (j : ℕ) (hj : j ≤ n) (x : E) : |fderiv ℝ (V j) x u| ≤ D * ‖u‖ := by
    obtain ⟨D₂, K, h⟩ := hreg hj
    exact ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le x) u
  have hi := integrable_exp_mul_recursion hA hexp hV hn
  have hf (i : Fin n) (x : E) := fderiv_recursion_apply hA hexp hV hn i x u
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (sum_integral_variance_step_eq hA hVm hi hV hm hb hf)
  obtain ⟨D₂, K, h⟩ := hreg i.isLt
  exact integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
    (integrable_variance_step hA hVm hi hV hm hb hf i) (ae_of_all _ fun y =>
      h.sq_norm_integral_fderiv_fderiv_comp_le_variance
        (fun x v => fderiv_fderiv_recursion_nonneg hA hexp hV hn hζ hpos i.isLt x v)
        (hζ i i.isLt) _ u (L i))

end ProbabilityTheory
