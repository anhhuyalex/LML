/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The Parisi formula for the Ising perceptron

Let `f` be a measurable activation function of linear growth, for example a bounded one. The free
energy per spin of the perceptron with `N` Ising spins and `M N` Gaussian patterns, `M N / N → α`,
converges to the variational value `perceptronParisiValue f α` in mean, in mean square and in
probability. This is the case of linear growth of the formula for integrable activation functions
(`IntegrableActivation.lean`).

The paper states the theorem for bounded Borel functions, `α > 0` and `M N = ⌊α N⌋`. Here `f` may
have linear growth, `α = 0` is allowed, and `M N` is any sequence with `M N / N → α`.

## Main results

* `SpinGlasses.tendsto_integral_perceptronFreeEnergy`: convergence in mean.
* `SpinGlasses.tendsto_integral_sq_perceptronFreeEnergy_sub`: convergence in mean square.
* `SpinGlasses.tendsto_measureReal_perceptronFreeEnergy_sub`: convergence in probability.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {α : ℝ} {M : ℕ → ℕ}

/-- **The Parisi formula for the Ising perceptron** (OpenAI, Theorem 2.3). -/
theorem tendsto_integral_perceptronFreeEnergy (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨hi, he⟩ := integrable_and_integrable_exp_of_isBigO hf hfO
  exact tendsto_integral_perceptronFreeEnergy_of_integrable hf hi he hα hM

/-- The limit for smooth activations with compact support. -/
theorem tendsto_integral_perceptronFreeEnergy_of_contDiff (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  exact tendsto_integral_perceptronFreeEnergy hf.continuous.measurable
    (isBigO_one_add_abs_of_forall_abs_le hB) hα hM

/-- The exponential of the absolute value of an activation of linear growth is integrable. -/
theorem integrable_exp_abs_of_isBigO (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|) :
    Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1) := by
  simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO (U := fun y => |f y|)
    (continuous_abs.measurable.comp hf) (isBigO_abs_left.2 hfO) 1 0 1

/-- **The free energy per spin converges in mean square** to the variational value. -/
theorem tendsto_integral_sq_perceptronFreeEnergy_sub (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α) ^ 2 ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨hi, he⟩ := integrable_and_integrable_exp_of_isBigO hf hfO
  have h := tendsto_integral_sq_isingPatternFreeEnergy_sub (ν := Measure.dirac ())
    (isIntegrableActivation_const hf hi he) ((integrable_exp_abs_of_isBigO hf hfO).comp_snd _) hα hM
  rw [randomPerceptronParisiValue_const] at h
  exact h.congr fun N => integral_comp_isingPatternFreeEnergy_const_eq hf N (M N)
    (F := fun t => ((N : ℝ)⁻¹ * t - perceptronParisiValue f α) ^ 2) (by fun_prop)

/-- **The free energy per spin converges in probability** to the variational value. -/
theorem tendsto_measureReal_perceptronFreeEnergy_sub (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x | ε ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α|}) atTop (𝓝 0) := by
  obtain ⟨hi, he⟩ := integrable_and_integrable_exp_of_isBigO hf hfO
  exact tendsto_measureReal_perceptronFreeEnergy_sub_of_integrable hf hi he hα hM hε

end SpinGlasses
