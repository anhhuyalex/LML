/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation

/-!
# The smoothing of the exponential of a Lipschitz function

Let `f` be a real function and let `G` be a standard Gaussian variable. The smoothing of `f` with
the variance `s` is the function `x ↦ log 𝔼 exp f(x + √s G)`. Two smoothings give one smoothing with
the sum of the variances. If `f` is Lipschitz with the constant `K`, then the smoothing with a
positive variance is twice differentiable, the first derivative is at most `K`, and the second
derivative has a bound that depends only on `K` and on the variance.

## Main results

* `ProbabilityTheory.log_integral_exp_log_integral_exp_sqrt_gaussianReal`: two smoothings.
* `ProbabilityTheory.exists_bounds_log_integral_exp_comp_add_of_lipschitzWith`: the bounds of the
  derivatives.
-/

public section

open MeasureTheory Asymptotics
open scoped NNReal Topology

namespace ProbabilityTheory

/-- **Two smoothings.** The smoothing with the variance `S - T`, followed by the smoothing with the
variance `T - c`, is the smoothing with the variance `S - c`. The function `f` is measurable and
grows at most linearly. -/
theorem log_integral_exp_log_integral_exp_sqrt_gaussianReal {f : ℝ → ℝ} (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {c S T : ℝ} (hc : c ≤ T) (hT : T ≤ S) (x : ℝ) :
    Real.log (∫ y, Real.exp (Real.log (∫ ξ, Real.exp (f (x + √(T - c) * y + √(S - T) * ξ))
      ∂gaussianReal 0 1)) ∂gaussianReal 0 1) =
        Real.log (∫ y, Real.exp (f (x + √(S - c) * y)) ∂gaussianReal 0 1) := by
  have h := logMeanExp_logMeanExp_comp_gaussianReal hf (t := 1) (x := x) (a := √(T - c))
    (b := √(S - T)) (c := √(S - c)) (by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring)
    (fun h => absurd h one_ne_zero) (integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 x _)
  simpa only [logMeanExp_one] using h

/-- **The derivatives of the smoothing of a Lipschitz function.** Let `s ≠ 0`. For all functions `f`
with the Lipschitz constant `K`, the function `x ↦ log 𝔼 exp f(x + s G)` is twice differentiable,
its first derivative is at most `K`, and its second derivative has a bound that does not depend on
`f`. -/
theorem exists_bounds_log_integral_exp_comp_add_of_lipschitzWith (K : ℝ≥0) {s : ℝ} (hs : s ≠ 0) :
    ∃ D₂ : ℝ, ∀ {f : ℝ → ℝ}, LipschitzWith K f →
      Differentiable ℝ (fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) ∧
      (∀ x, |deriv (fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) x|
        ≤ K) ∧
      Differentiable ℝ (deriv fun x =>
        Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) ∧
      ∀ x, |deriv (deriv fun x =>
        Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) x| ≤ D₂ := by
  obtain ⟨D₂, h2⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le (K : ℝ)
    |s| (abs_pos.2 hs) two_ne_zero
  refine ⟨D₂, fun {f} hf => ?_⟩
  have hC := hf.abs_sub_le_mul_one_add_abs_sub
  have hm := hf.continuous.measurable
  obtain ⟨h3, h4, -⟩ := differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hm hC hs
  refine ⟨h3, fun x => ?_, h4, fun x => ?_⟩
  · have := hf.logMeanExp_comp_add_mul_gaussianReal 1 s
    simp only [logMeanExp_one] at this
    exact norm_deriv_le_of_lipschitz this
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2 _ le_rfl le_rfl _ hm hC x

end ProbabilityTheory
