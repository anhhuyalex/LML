/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenLipschitzApproximation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionQuadraticCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Replica symmetry for even convex activations of quadratic growth

Let the activation `f` of the Ising perceptron be even with `0 ≤ f'' ≤ L` and `L < 1`. All functions
in the recursions that start from `f` and have a total variance of at most `1` have second
derivatives in `[0, L / (1 - L)]`. So for `α (L / (1 - L))² ≤ 1` the constant path `0` is a
minimizer in the variational formula, and the variational value is the annealed value
`α log 𝔼 exp f(G)`.

The theorem `perceptronParisiValue_eq_of_even_of_curvature` has this conclusion for activations with
a bounded derivative. Here `f` may have quadratic growth. It is the limit of Lipschitz functions
`g n ≤ f` with the same bounds of the second derivative, and the variational value is monotone in
the activation. So no continuity theorem for the variational value is needed.

## Main results

* `SpinGlasses.perceptronParisiValue_eq_of_even_of_deriv_deriv_mem_Icc`: the annealed value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {α L : ℝ}

/-- An even function with `0 ≤ f'' ≤ L < 1` and its exponential are integrable for the Gaussian
law. -/
theorem integrable_and_integrable_exp_of_even_of_deriv_deriv_mem_Icc (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hL : ∀ x, deriv (deriv f) x ∈ Icc 0 L) (hL1 : L < 1)
    (heven : f.Even) : Integrable f (gaussianReal 0 1) ∧
      Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1) := by
  have h := heven.mem_Icc_of_deriv_deriv_mem_Icc hf hf' hL
  have hm := hf.continuous.measurable
  constructor
  · refine integrable_of_le_of_le hm.aestronglyMeasurable (ae_of_all _ fun x => (h x).1)
      (ae_of_all _ fun x => (h x).2) (integrable_const _)
      ((integrable_const _).add ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _))
  · refine ((integrable_exp_mul_sq_gaussianReal (l := L / 2) (by linarith)).const_mul
      (Real.exp (f 0))).mono' hm.exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.2 (h x).2

/-- **Replica symmetry for even convex activations of quadratic growth.** Let `f` be even with
`0 ≤ f'' ≤ L` and `L < 1`, and let `α (L / (1 - L))² ≤ 1`. Then the variational value of the Ising
perceptron is the annealed value `α log 𝔼 exp f(G)`. -/
theorem perceptronParisiValue_eq_of_even_of_deriv_deriv_mem_Icc (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hL : ∀ x, deriv (deriv f) x ∈ Icc 0 L) (hL1 : L < 1)
    (heven : f.Even) (hα : 0 ≤ α) (hαL : α * (L / (1 - L)) ^ 2 ≤ 1) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) := by
  have hL0 : 0 ≤ L := (hL 0).1.trans (hL 0).2
  have hm := hf.continuous.measurable
  obtain ⟨hi, he⟩ :=
    integrable_and_integrable_exp_of_even_of_deriv_deriv_mem_Icc hf hf' hL hL1 heven
  refine le_antisymm (perceptronParisiValue_mem_Icc_of_integrable hm hi he hα).2 ?_
  obtain ⟨g, hg, hlim⟩ :=
    heven.exists_lipschitz_approximation_of_deriv_deriv_mem_Icc hf hf' hL
  have hexp : Tendsto (fun n => ∫ y, Real.exp (g n y) ∂gaussianReal 0 1) atTop
      (𝓝 (∫ y, Real.exp (f y) ∂gaussianReal 0 1)) :=
    tendsto_integral_of_dominated_convergence (fun y => Real.exp (f y))
      (fun n => (hg n).2.1.continuous.measurable.exp.aestronglyMeasurable) he
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((hg n).2.2.2.2.2 y).2)
      (ae_of_all _ fun y => (Real.continuous_exp.tendsto _).comp (hlim y))
  refine le_of_tendsto' ((hexp.log (integral_exp_pos he).ne').const_mul α) fun n => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg n
  have h5' (x : ℝ) : |deriv (deriv (g n)) x| ≤ L := by
    rw [abs_of_nonneg (h5 x).1]
    exact (h5 x).2
  have hcurv (r : ℕ) (ζ δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1)
      (hδ : ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1) (x : ℝ) :
      |deriv (deriv (parisiRecursion (g n) r ζ δ)) x| ≤ L / (1 - L) := by
    have h7 := mul_le_of_le_one_left hL0 hδ
    exact (abs_deriv_deriv_parisiRecursion_le_div h2 h3 h4 h5' δ hζ (h7.trans_lt hL1) x).trans
      (div_le_div_of_nonneg_left hL0 (sub_pos.2 hL1) (by linarith))
  rw [← perceptronParisiValue_eq_of_even_of_curvature h2 h3 h4 h5' hcurv h1 hα hαL]
  obtain ⟨h7, h8⟩ := integrable_and_integrable_exp_of_isBigO h2.continuous.measurable
    (h2.lipschitzWith_of_abs_deriv_le h3).isBigO_one_add_abs
  exact perceptronParisiValue_mono_of_integrable h2.continuous.measurable h7 h8 hm hi he hα
    fun x => (h6 x).2

end SpinGlasses
