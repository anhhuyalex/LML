/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence

/-!
# The Parisi formula of the Ising perceptron for integrable activation functions

The limit theorem holds for every measurable `f` such that `f(G)` and `exp f(G)` are integrable for
a standard Gaussian `G`. No bound for the growth of `f` is needed. This is the formula for random
activation functions (`RandomActivationFormula.lean`) if the function does not depend on the type of
the pattern.

## Main results

* `SpinGlasses.isIntegrableActivation_const`: the integrability conditions for one function.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_of_integrable`,
  `SpinGlasses.tendsto_measureReal_perceptronFreeEnergy_sub_of_integrable`: the free energy per spin
  converges to the variational value in `L¹`, in mean and in probability.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Function

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {α ε : ℝ} {M : ℕ → ℕ}

/-- **The integrability conditions for one activation function:** `f(G)` and `exp f(G)` are
integrable. -/
theorem isIntegrableActivation_const {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsFiniteMeasure ν] (hf : Measurable f) (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) :
    IsIntegrableActivation ν fun _ => f :=
  ⟨hf.comp measurable_snd, hi.comp_snd ν, ae_of_all _ fun _ => he, integrable_const _⟩

/-- The free energy is integrable if `f(G)` and `exp f(G)` are. -/
theorem integrable_perceptronFreeEnergy_of_integrable {N : ℕ} (hN : N ≠ 0) (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (m : ℕ) :
    Integrable (fun x => perceptronFreeEnergy f x) patternLaw[m, N] :=
  ((measurePreserving_snd_pi_prod (ν := Measure.dirac ()) fun _ : Fin m => _).integrable_comp
    (measurable_perceptronFreeEnergy hf).aestronglyMeasurable).1
      ((isIntegrableActivation_const hf hi he).integrable_isingPatternFreeEnergy hN m)

/-- **The Parisi formula for integrable activation functions** (OpenAI, Theorem 8.3). If `f(G)` and
`exp f(G)` are integrable, then the free energy per spin converges in `L¹` to the variational
value. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have h := (isIntegrableActivation_const (ν := Measure.dirac ())
    hf hi he).tendsto_integral_abs_isingPatternFreeEnergy_sub hα hM
  rw [randomPerceptronParisiValue_const] at h
  exact h.congr fun N => integral_comp_isingPatternFreeEnergy_const_eq hf _
    (F := fun t => |(N : ℝ)⁻¹ * t - perceptronParisiValue f α|) (by fun_prop)

/-- The mean free energy per spin converges to the variational value if `f(G)` and `exp f(G)` are
integrable. -/
theorem tendsto_integral_perceptronFreeEnergy_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  simpa only [integral_isingPatternFreeEnergy_const_eq hf, randomPerceptronParisiValue_const] using
    (isIntegrableActivation_const (ν := Measure.dirac ())
      hf hi he).tendsto_integral_isingPatternFreeEnergy hα hM

/-- The free energy per spin converges in probability to the variational value if `f(G)` and
`exp f(G)` are integrable. -/
theorem tendsto_measureReal_perceptronFreeEnergy_sub_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x | ε ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_abs ((eventually_ne_atTop 0).mono fun N hN =>
    ((integrable_perceptronFreeEnergy_of_integrable hN hf hi he (M N)).const_mul _).sub
      (integrable_const _))
    (tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable hf hi he hα hM) hε

end SpinGlasses
