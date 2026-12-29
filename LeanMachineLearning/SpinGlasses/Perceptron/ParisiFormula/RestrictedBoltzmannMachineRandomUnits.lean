/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.CGFGaussianPoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GaussianField
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachine
public import Mathlib.Probability.Kernel.Defs

/-!
# Random restricted Boltzmann machines whose hidden units have random laws

The visible units are `N` uniform signs and the couplings are `β N^{-1/2}` times independent
standard Gaussian variables. Every hidden unit has an independent random type `θ` with the law `ν`,
and a hidden unit of the type `θ` has the law `μ θ`. The main example is a random bias: the type is
a real number `b`, and `μ b` has the density `exp (b t)` with respect to a common law.

If the hidden units are integrated out, then a hidden unit of the type `θ` becomes a pattern of the
Ising perceptron with the activation `y ↦ log ∫ exp (β y t) dμ θ (t)`. So the free energy converges
to the variational value for random activation functions.

## Main results

* `SpinGlasses.IsIntegrableActivation.tendsto_integral_abs_bipartiteFreeEnergy_sub`,
  `SpinGlasses.IsIntegrableActivation.tendsto_integral_bipartiteFreeEnergy`: the limit in `L¹` and
  in mean if the activations satisfy the integrability conditions of the Parisi formula.
* `SpinGlasses.isIntegrableActivation_cgf_kernel_add_mul`: sufficient conditions for hidden units
  with random laws and random biases.
* `SpinGlasses.tendsto_bipartiteFreeEnergy_kernel`: **the Parisi formula for hidden units with
  random laws**.
* `SpinGlasses.tendsto_bipartiteFreeEnergy_bias`: **the Parisi formula for random biases**.
* `SpinGlasses.integrable_log_integral_exp_bias_of_abs_le`: its conditions hold for bounded hidden
  units if the bias has a finite mean absolute value.

## References

* A. Barra, G. Genovese, P. Sollich, D. Tantari, *Phase diagram of restricted Boltzmann machines and
  generalised Hopfield networks with arbitrary priors*, arXiv:1702.05882.
* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1: patterns
  with independent random activation functions.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open TauCeti.Probability (rademacherMeasure)
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {α β : ℝ}
  {M : ℕ → ℕ}

section General

variable {μ : Θ → Measure ℝ} [∀ θ, SigmaFinite (μ θ)] [∀ θ, NeZero (μ θ)]

/-- For almost all types, the free energy of the restricted Boltzmann machine is that of patterns
with random activation functions. -/
private theorem ae_bipartiteFreeEnergy_eq
    (hμ : ∀ᵐ θ ∂ν, ∀ y, Integrable (fun t => Real.exp (β * y * t)) (μ θ)) (N m : ℕ) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin m => typedPatternLaw[ν, N],
      bipartiteFreeEnergy (fun _ => rademacherMeasure) (fun a => μ (x a).1)
        ((β / √N) • Matrix.of fun a => (x a).2) =
      isingPatternFreeEnergy typedEnergy[N, fun θ y => cgf id (μ θ) (β * y)] x := by
  have h : ∀ᵐ x ∂Measure.pi fun _ : Fin m => typedPatternLaw[ν, N], ∀ a,
      ∀ y, Integrable (fun t => Real.exp (β * y * t)) (μ (x a).1) :=
    ae_all_iff.2 fun a => (Measure.quasiMeasurePreserving_fst.comp
      (Measure.quasiMeasurePreserving_eval _ a)).ae hμ
  exact h.mono fun x hx => bipartiteFreeEnergy_rademacherMeasure_eq_isingPatternFreeEnergy hx

namespace IsIntegrableActivation

/-- **The free energy of a random restricted Boltzmann machine whose hidden units have random laws
converges in `L¹`.** The visible units are `N` uniform signs. The hidden units have independent
types `θ` with the law `ν`, and the σ-finite law of a unit of the type `θ` is `μ θ ≠ 0`. The
couplings are `β N^{-1/2}` times independent standard Gaussian variables. For almost every type let
`exp (β y t)` be `μ θ`-integrable for all `y`, and let the activations
`f θ y = log ∫ exp (β y t) dμ θ (t)` satisfy the integrability conditions. If `M N / N → α` with
`α ≥ 0`, then the free energy per visible unit converges to the variational value of the Ising
perceptron with the random activation functions `f θ`. -/
theorem tendsto_integral_abs_bipartiteFreeEnergy_sub
    (hf : IsIntegrableActivation ν fun θ y => cgf id (μ θ) (β * y))
    (hμ : ∀ᵐ θ ∂ν, ∀ y, Integrable (fun t => Real.exp (β * y * t)) (μ θ)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2) -
          randomPerceptronParisiValue ν (fun θ y => cgf id (μ θ) (β * y)) α|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) :=
  (hf.tendsto_integral_abs_isingPatternFreeEnergy_sub hα hM).congr fun N =>
    integral_congr_ae ((ae_bipartiteFreeEnergy_eq hμ N (M N)).mono fun x hx => by simp only [hx])

/-- **The mean free energy of a random restricted Boltzmann machine whose hidden units have random
laws converges** to the variational value, under the conditions of
`IsIntegrableActivation.tendsto_integral_abs_bipartiteFreeEnergy_sub`. -/
theorem tendsto_integral_bipartiteFreeEnergy
    (hf : IsIntegrableActivation ν fun θ y => cgf id (μ θ) (β * y))
    (hμ : ∀ᵐ θ ∂ν, ∀ y, Integrable (fun t => Real.exp (β * y * t)) (μ θ)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2)
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (randomPerceptronParisiValue ν (fun θ y => cgf id (μ θ) (β * y)) α)) :=
  (hf.tendsto_integral_isingPatternFreeEnergy hα hM).congr fun N => congrArg _
    (integral_congr_ae ((ae_bipartiteFreeEnergy_eq hμ N (M N)).mono fun _ hx => hx.symm))

end IsIntegrableActivation

end General

/-! ### Sufficient conditions -/

/-- **The conditions for hidden units with random laws and random biases.** Let `κ θ ≠ 0` be a
random measure on `ℝ` and let the bias `h θ` be measurable. Let `exp (h θ t + β² t² / 2)` be
`κ θ`-integrable for almost every `θ`, and let the logarithms of its integral and of the integral of
`exp (h θ t)` be integrable over `θ`. Then the activations `log ∫ exp ((h θ + β y) t) dκ θ (t)`
satisfy the integrability conditions. For `h = 0` the last logarithm is that of the mass of `κ θ`,
which is `0` for probability measures. -/
theorem isIntegrableActivation_cgf_kernel_add_mul {κ : Kernel Θ ℝ} [IsSFiniteKernel κ]
    [∀ θ, NeZero (κ θ)] {h : Θ → ℝ} (hh : Measurable h)
    (hi : ∀ᵐ θ ∂ν, Integrable (fun t => Real.exp (h θ * t + β ^ 2 / 2 * t ^ 2)) (κ θ))
    (hl : Integrable
      (fun θ => Real.log (∫ t, Real.exp (h θ * t + β ^ 2 / 2 * t ^ 2) ∂κ θ)) ν)
    (hc : Integrable (fun θ => cgf id (κ θ) (h θ)) ν) :
    IsIntegrableActivation ν fun θ y => cgf id (κ θ) (h θ + β * y) := by
  have hX : Measurable (uncurry fun (_ : Θ) (t : ℝ) => id t) := measurable_snd
  exact ⟨(measurable_uncurry_cgf_kernel hX).comp
      (by fun_prop : Measurable fun p : Θ × ℝ => (p.1, h p.1 + β * p.2)),
    integrable_uncurry_cgf_kernel_add_mul_gaussianReal hX hh hi hl hc,
    hi.mono fun θ h => integrable_exp_cgf_add_mul_gaussianReal aemeasurable_id h,
    hl.congr (hi.mono fun θ h =>
      congrArg Real.log (integral_exp_cgf_add_mul_gaussianReal aemeasurable_id h).symm)⟩

/-- **The Parisi formula for random restricted Boltzmann machines whose hidden units have random
laws**. The visible units are `N` uniform signs, the hidden units have independent types
`θ` with the law `ν`, and the law of a unit of the type `θ` is `κ θ ≠ 0`. The couplings are
`β N^{-1/2}` times independent standard Gaussian variables. Let `exp (β² t² / 2)` be
`κ θ`-integrable for almost every `θ`, and let the logarithms of its integral and of the mass of
`κ θ` be integrable over `θ`. If `M N / N → α` with `α ≥ 0`, then the free energy per visible unit
converges, in `L¹` and in mean, to the variational value for the random activation functions
`y ↦ log ∫ exp (β y t) dκ θ (t)`. -/
theorem tendsto_bipartiteFreeEnergy_kernel {κ : Kernel Θ ℝ} [IsSFiniteKernel κ]
    [∀ θ, SigmaFinite (κ θ)] [∀ θ, NeZero (κ θ)]
    (hi : ∀ᵐ θ ∂ν, Integrable (fun t => Real.exp (β ^ 2 / 2 * t ^ 2)) (κ θ))
    (hl : Integrable (fun θ => Real.log (∫ t, Real.exp (β ^ 2 / 2 * t ^ 2) ∂κ θ)) ν)
    (hm : Integrable (fun θ => Real.log ((κ θ).real univ)) ν) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => κ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2) -
          randomPerceptronParisiValue ν (fun θ y => cgf id (κ θ) (β * y)) α|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => κ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2)
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (randomPerceptronParisiValue ν (fun θ y => cgf id (κ θ) (β * y)) α)) := by
  have hf := isIntegrableActivation_cgf_kernel_add_mul (h := fun _ : Θ => (0 : ℝ))
    measurable_const (by simpa using hi) (by simpa using hl) (by simpa [cgf_zero'] using hm)
  simp only [zero_add] at hf
  have hμ : ∀ᵐ θ ∂ν, ∀ y, Integrable (fun t => Real.exp (β * y * t)) (κ θ) :=
    hi.mono fun θ h y => by
      simpa using integrable_exp_add_mul_mul_of_sq (x := 0) aemeasurable_id (by simpa using h) y
  exact ⟨hf.tendsto_integral_abs_bipartiteFreeEnergy_sub hμ hα hM,
    hf.tendsto_integral_bipartiteFreeEnergy hμ hα hM⟩

/-! ### Random biases -/

section Bias

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {μ : Measure ℝ} {B : ℝ}

/-- A bias `b` translates the integrals of `exp (y t)`. -/
private theorem integrable_and_cgf_withDensity_exp_mul (b y : ℝ) :
    (Integrable (fun t => Real.exp (y * t))
      (μ.withDensity fun t => ENNReal.ofReal (Real.exp (b * t))) ↔
        Integrable (fun t => Real.exp ((b + y) * t)) μ) ∧
    cgf id (μ.withDensity fun t => ENNReal.ofReal (Real.exp (b * t))) y = cgf id μ (b + y) := by
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (b * t)) := by fun_prop
  have hfin : ∀ᵐ t ∂μ, ENNReal.ofReal (Real.exp (b * t)) < ⊤ := .of_forall fun _ => by simp
  have e (t : ℝ) : Real.exp (b * t) * Real.exp (y * t) = Real.exp ((b + y) * t) := by
    rw [← Real.exp_add, add_mul]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hm hfin]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, e]
  · simp only [cgf, mgf, id_eq]
    rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, e]

/-- The mass of a biased measure is not zero. -/
private theorem neZero_withDensity_exp_mul [NeZero μ] (b : ℝ) :
    NeZero (μ.withDensity fun t => ENNReal.ofReal (Real.exp (b * t))) := by
  refine ⟨fun h => NeZero.ne μ ?_⟩
  rw [withDensity_eq_zero_iff (by fun_prop)] at h
  refine ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 (h.mono fun t ht => ?_))
  simp [(Real.exp_pos (b * t)).not_ge] at ht

/-- **The Parisi formula for random restricted Boltzmann machines with random biases.** The visible
units are `N` uniform signs. Let `μ ≠ 0` be a σ-finite measure. The hidden units have independent
biases `b` with the law `ρ`: the law of a hidden unit with the bias `b` has the density `exp (b t)`
with respect to `μ`. The couplings are `β N^{-1/2}` times independent standard Gaussian variables.
Let `exp (b t + β² t² / 2)` be `μ`-integrable for `ρ`-almost every `b`, and let the logarithms of
its integral and of the integral of `exp (b t)` be `ρ`-integrable over `b`. If `M N / N → α` with
`α ≥ 0`, then the free energy per visible unit converges, in `L¹` and in mean, to the variational
value for the random activation functions `y ↦ log ∫ exp ((b + β y) t) dμ(t)`. -/
theorem tendsto_bipartiteFreeEnergy_bias [SigmaFinite μ] [NeZero μ]
    (hi : ∀ᵐ b ∂ρ, Integrable (fun t => Real.exp (b * t + β ^ 2 / 2 * t ^ 2)) μ)
    (hl : Integrable (fun b => Real.log (∫ t, Real.exp (b * t + β ^ 2 / 2 * t ^ 2) ∂μ)) ρ)
    (hc : Integrable (cgf id μ) ρ) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ.withDensity fun t => ENNReal.ofReal (Real.exp ((x a).1 * t)))
          ((β / √N) • Matrix.of fun a => (x a).2) -
          randomPerceptronParisiValue ρ (fun b y => cgf id μ (b + β * y)) α|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ρ, N])) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ.withDensity fun t => ENNReal.ofReal (Real.exp ((x a).1 * t)))
          ((β / √N) • Matrix.of fun a => (x a).2)
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ρ, N])) atTop
        (𝓝 (randomPerceptronParisiValue ρ (fun b y => cgf id μ (b + β * y)) α)) := by
  have _ (b : ℝ) : NeZero (Kernel.const ℝ μ b) := by rwa [Kernel.const_apply]
  have hf := isIntegrableActivation_cgf_kernel_add_mul (κ := Kernel.const ℝ μ) (h := id)
    measurable_id hi hl hc
  simp only [Kernel.const_apply, id_eq] at hf
  have _ (b : ℝ) := neZero_withDensity_exp_mul (μ := μ) b
  have e := fun b y => (integrable_and_cgf_withDensity_exp_mul (μ := μ) b y).2
  have hμ : ∀ᵐ b ∂ρ, ∀ y, Integrable (fun t => Real.exp (β * y * t))
      (μ.withDensity fun t => ENNReal.ofReal (Real.exp (b * t))) := hi.mono fun b h y =>
    (integrable_and_cgf_withDensity_exp_mul b _).1.2
      (integrable_exp_add_mul_mul_of_sq aemeasurable_id h y)
  simp only [← e] at hf ⊢
  exact ⟨hf.tendsto_integral_abs_bipartiteFreeEnergy_sub hμ hα hM,
    hf.tendsto_integral_bipartiteFreeEnergy hμ hα hM⟩

/-- **Bounded hidden units.** If `μ ≠ 0` is a finite measure on `[-B, B]` and the bias has a finite
mean absolute value, then the conditions of `tendsto_bipartiteFreeEnergy_bias` hold for every
`β`. -/
theorem integrable_log_integral_exp_bias_of_abs_le [IsFiniteMeasure μ] [NeZero μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hρ : Integrable id ρ) (β : ℝ) :
    (∀ b, Integrable (fun t => Real.exp (b * t + β ^ 2 / 2 * t ^ 2)) μ) ∧
      Integrable (fun b => Real.log (∫ t, Real.exp (b * t + β ^ 2 / 2 * t ^ 2) ∂μ)) ρ ∧
        Integrable (cgf id μ) ρ := by
  have key (c : ℝ) : Integrable (fun b => Real.log (∫ t, Real.exp (b * t + c * t ^ 2) ∂μ)) ρ := by
    have hsm : StronglyMeasurable fun b => ∫ t, Real.exp (b * t + c * t ^ 2) ∂μ :=
      StronglyMeasurable.integral_prod_right
        (f := fun (b : ℝ) t => Real.exp (b * t + c * t ^ 2)) (by fun_prop)
    refine ((hρ.abs.mul_const B).add (integrable_const (|c| * B ^ 2 +
      |Real.log (μ.real univ)|))).mono' hsm.measurable.log.aestronglyMeasurable
        (.of_forall fun b => ?_)
    have h := abs_log_integral_exp_sub_log_measureReal_le (μ := μ)
      (f := fun t => b * t + c * t ^ 2) (C := |b| * B + |c| * B ^ 2) (by fun_prop)
      (hb.mono fun t ht => (abs_add_le _ _).trans (add_le_add
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          ((abs_pow t 2).trans_le (pow_le_pow_left₀ (abs_nonneg t) ht 2)) (abs_nonneg _)))))
    simp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
    linarith only [h, abs_sub_abs_le_abs_sub (Real.log (∫ t, Real.exp (b * t + c * t ^ 2) ∂μ))
      (Real.log (μ.real univ))]
  refine ⟨fun b => integrable_exp_mul_add_mul_sq_of_mem_Icc (X := id) aemeasurable_id
    (hb.mono fun t ht => abs_le.1 ht) b _, key _, (key 0).congr (.of_forall fun b => ?_)⟩
  simp [cgf, mgf]

end Bias

end SpinGlasses
