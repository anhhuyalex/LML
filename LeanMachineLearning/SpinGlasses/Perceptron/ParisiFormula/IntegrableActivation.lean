/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The Parisi formula of the Ising perceptron for integrable activation functions

The limit theorem holds for every measurable `f` such that `f(G)` and `exp f(G)` are integrable for
a standard Gaussian `G`. No bound for the growth of `f` is needed. This is the formula for random
activation functions (`RandomActivationFormula.lean`) if the function does not depend on the type of
the pattern.

## Main results

* `SpinGlasses.isIntegrableActivation_const`: the integrability conditions for one function.
* `SpinGlasses.integrable_perceptronFreeEnergy_of_ae_abs_le`: the free energy is integrable for a
  continuous activation function and bounded entries of the patterns.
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

/-- For a continuous activation function the free energy is continuous in the patterns. -/
@[fun_prop]
theorem continuous_perceptronFreeEnergy (hf : Continuous f) {N m : ℕ} :
    Continuous fun x : Fin m → Fin N → ℝ => perceptronFreeEnergy f x := by
  simp only [perceptronFreeEnergy_def]
  exact Continuous.log (by fun_prop) fun x => (mul_pos (by positivity)
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty)).ne'

/-- **Bounded entries:** for a continuous activation function and independent entries with
`|x a i| ≤ K` almost surely, the free energy is integrable. The growth of `f` plays no role. -/
theorem integrable_perceptronFreeEnergy_of_ae_abs_le (hf : Continuous f) {N m : ℕ}
    {μ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (μ a i)] {K : ℝ}
    (hK : ∀ a i, ∀ᵐ y ∂μ a i, |y| ≤ K) :
    Integrable (fun x => perceptronFreeEnergy f x) (Measure.pi fun a => Measure.pi (μ a)) := by
  refine integrable_comp_of_ae_mem_isCompact (X := id) (isCompact_univ_pi fun _ : Fin m =>
    isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := -K) (b := K)) aestronglyMeasurable_id
    ?_ (continuous_perceptronFreeEnergy hf)
  filter_upwards [Measure.ae_pi_of_ae (p := fun a (y : Fin N → ℝ) => ∀ i, |y i| ≤ K) fun a =>
    Measure.ae_pi_of_ae (p := fun i y => |y| ≤ K) (hK a)] with x hx
  exact fun a _ i _ => abs_le.1 (hx a i)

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
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have h := (isIntegrableActivation_const (ν := Measure.dirac ())
    hf hi he).tendsto_integral_abs_isingPatternFreeEnergy_sub hM
  rw [randomPerceptronParisiValue_const] at h
  exact h.congr fun N => integral_comp_isingPatternFreeEnergy_const_eq hf _
    (F := fun t => |(N : ℝ)⁻¹ * t - perceptronParisiValue f α|) (by fun_prop)

/-- The mean free energy per spin converges to the variational value if `f(G)` and `exp f(G)` are
integrable. -/
theorem tendsto_integral_perceptronFreeEnergy_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  simpa only [integral_isingPatternFreeEnergy_const_eq hf, randomPerceptronParisiValue_const] using
    (isIntegrableActivation_const (ν := Measure.dirac ())
      hf hi he).tendsto_integral_isingPatternFreeEnergy hM

/-- The free energy per spin converges in probability to the variational value if `f(G)` and
`exp f(G)` are integrable. -/
theorem tendsto_measureReal_perceptronFreeEnergy_sub_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x | ε ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_abs ((eventually_ne_atTop 0).mono fun N hN =>
    ((integrable_perceptronFreeEnergy_of_integrable hN hf hi he (M N)).const_mul _).sub
      (integrable_const _))
    (tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable hf hi he hM) hε

end SpinGlasses
