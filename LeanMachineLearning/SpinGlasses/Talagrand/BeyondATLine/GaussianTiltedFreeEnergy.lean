/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.FreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivSign
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Free energy of a Gaussian field tilted by a deterministic observable

For a finite configuration space `α`, a linear Gaussian field `x ↦ a x ⬝ᵥ g` of an i.i.d. standard
Gaussian disorder `g`, an offset `d` and a tilt `b`, put
`Z(s, g) = ∑ₓ exp (a x ⬝ᵥ g + d x + s b x)`.  This file proves the concentration of `log Z(s, ·)`
which is needed for the coupled free energy of Talagrand's Section 1.9:

* `hasSubgaussianMGF_log_sum_exp_tilt`, `measureReal_abs_sub_integral_log_sum_exp_tilt_ge_le`:
  Gaussian concentration of `log Z(s)`.

The convexity of `s ↦ 𝔼 log Z(s, ·)` and its derivative `𝔼 ⟨b⟩_s` hold for any random energy:
`ProbabilityTheory.convexOn_integral_log_sum_exp_add_mul` and
`ProbabilityTheory.hasDerivAt_integral_log_sum_exp_add_mul_random`
(`Gibbs/ObservableConcentration`).

The model-free inputs live elsewhere: convexity of the finite log-partition function in a tilt and
the lower bound by the Gibbs mass of a set (`convexOn_log_sum_exp_add_mul`,
`log_sum_exp_add_sub_ge`, ForMathlib `LogSumExpTilt`), the tail union bound
(`MeasureTheory.lt_integral_sub_of_tail`, ForMathlib `MeanLeTail`), the derivative separation for
convex functions (`deriv_sub_deriv_gt_of_convex`, ForMathlib `DerivSign`) and the measurability of
Gibbs masses (`measurable_gibbs_mass`, `integrable_gibbs_mass`, `Gibbs/GibbsMeasure`).

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix

namespace SpinGlasses

section GaussianTilt

variable {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ] (a : α → κ → ℝ) (d b : α → ℝ)

/-- **The tilted log-partition function is sub-Gaussian:** if `a x ⬝ᵥ a x ≤ v` for all `x` then
`log Z(s) - 𝔼 log Z(s)` is sub-Gaussian with parameter `2 v`.  This is
`hasSubgaussianMGF_log_sum_exp` for the linear Gaussian field `x ↦ a x ⬝ᵥ g`. -/
theorem hasSubgaussianMGF_log_sum_exp_tilt {v : ℝ} (hv : ∀ x, a x ⬝ᵥ a x ≤ v) (s : ℝ) :
    HasSubgaussianMGF (fun g => Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x + s * b x)) -
      ∫ g', Real.log (∑ x, Real.exp (a x ⬝ᵥ g' + d x + s * b x))
        ∂(Measure.pi fun _ : κ => gaussianReal 0 1)) (2 * v.toNNReal)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have := hasSubgaussianMGF_log_sum_exp (g := fun x (g : κ → ℝ) => a x ⬝ᵥ g)
    (P := Measure.pi fun _ : κ => gaussianReal 0 1) (hasGaussianLaw_dotProduct_family a)
    (v := v) (fun x => by
      rw [show (fun g : κ → ℝ => (a x ⬝ᵥ g) ^ 2) = fun g => (a x ⬝ᵥ g) * (a x ⬝ᵥ g) from
        funext fun g => sq _, integral_dotProduct_mul_dotProduct_pi_gaussianReal]
      exact hv x) (fun x => d x + s * b x)
  simpa only [add_assoc] using this

/-- **Gaussian concentration of the tilted log-partition function:** if
`a x ⬝ᵥ a x ≤ v` for all `x` then
`ℙ(y ≤ |log Z(s) - 𝔼 log Z(s)|) ≤ 2 exp (-y² / (4 v))`. -/
theorem measureReal_abs_sub_integral_log_sum_exp_tilt_ge_le {v : ℝ} (hv : ∀ x, a x ⬝ᵥ a x ≤ v)
    (s : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (Measure.pi fun _ : κ => gaussianReal 0 1).real
      {g | y ≤ |Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x + s * b x)) -
        ∫ g', Real.log (∑ x, Real.exp (a x ⬝ᵥ g' + d x + s * b x))
          ∂(Measure.pi fun _ : κ => gaussianReal 0 1)|} ≤
      2 * Real.exp (-y ^ 2 / (4 * v)) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hv0 : 0 ≤ v := (dotProduct_self_star_nonneg (a x₀)).trans (hv x₀)
  have hc : 2 * ((2 * v.toNNReal : NNReal) : ℝ) = 4 * v := by
    push_cast
    rw [Real.coe_toNNReal _ hv0]
    ring
  simpa only [hc] using (hasSubgaussianMGF_log_sum_exp_tilt a d b hv s).measureReal_abs_ge_le hy

end GaussianTilt

end SpinGlasses
