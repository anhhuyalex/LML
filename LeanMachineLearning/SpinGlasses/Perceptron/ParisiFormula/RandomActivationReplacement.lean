/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.TailSetIntegral
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# Replacement of random activation functions

Let `f θ` be a random activation function, where `θ` has the law `ν`. The integrability conditions
for the Parisi formula are: `f θ (G)` is integrable over `(θ, G)`, `exp f θ (G)` is integrable over
`G` for almost every `θ`, and `log 𝔼_G exp f θ (G)` is integrable over `θ`. These are the conditions
under which the quenched and the annealed bounds of the free energy are finite. No exponential
moment over `θ` is needed.

If `f` is replaced by `g`, and the one-pattern free energies differ by at most a Gibbs average of an
error function `φ`, then the free energies of `M` patterns differ by at most a random variable with
the mean `M 𝔼 φ`, and the variational values at `α` differ by at most `α 𝔼 φ`. The error function
is needed, and not only the bound: the Gibbs average of `φ` has the mean `𝔼 φ`, because the
pattern is independent of the other patterns.

## Main definitions

* `SpinGlasses.IsIntegrableActivation`: the integrability conditions.
* `SpinGlasses.IsActivationReplacement`: `g` replaces `f` with the error function `φ`.

## Main results

* `SpinGlasses.IsActivationReplacement.abs_randomPerceptronParisiValue_sub_le`: the error of the
  variational value.
* `SpinGlasses.IsActivationReplacement.exists_integrable_abs_isingPatternFreeEnergy_sub_le`: the
  error of the free energy.
* `SpinGlasses.IsIntegrableActivation.exists_replacement_integrable_exp`,
  `SpinGlasses.exists_replacement_bounded`: replacement by bounded functions.
* `SpinGlasses.isActivationReplacement_of_abs_le`: replacement of a bounded function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f g φ : Θ → ℝ → ℝ} {α B δ : ℝ}

/-- **The integrability conditions for random activation functions.** For the law `ν` of the types
and a standard Gaussian variable `G`, the function `f θ (G)` is integrable over `(θ, G)`, the
function `exp f θ (G)` is integrable over `G` for almost every type `θ`, and the annealed value
`log 𝔼_G exp f θ (G)` is integrable over `θ`. -/
structure IsIntegrableActivation (ν : Measure Θ) (f : Θ → ℝ → ℝ) : Prop where
  /-- The activation function is a jointly measurable function of the type and of the field. -/
  measurable : Measurable (uncurry f)
  /-- The activation function is integrable over the type and the field. -/
  integrable : Integrable (uncurry f) (ν.prod (gaussianReal 0 1))
  /-- The exponential of the activation function has a finite mean for almost every type. -/
  ae_integrable_exp : ∀ᵐ θ ∂ν, Integrable (fun y => Real.exp (f θ y)) (gaussianReal 0 1)
  /-- The annealed value is integrable over the types. -/
  integrable_log : Integrable (fun θ => Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1)) ν

/-- **Replacement of a random activation function.** The function `φ ≥ 0` is integrable, and it
controls the error if `f` is replaced by `g`: for one pattern and every probability measure on the
configurations, and for the values of all step paths. -/
structure IsActivationReplacement (ν : Measure Θ) (f g φ : Θ → ℝ → ℝ) : Prop where
  /-- The error function is nonnegative. -/
  nonneg : ∀ θ y, 0 ≤ φ θ y
  /-- The error function is integrable. -/
  integrable : Integrable (uncurry φ) (ν.prod (gaussianReal 0 1))
  /-- The error of the free energy of one pattern is at most the average of `φ`. -/
  abs_log_integral_exp_sub_le : ∀ {N : ℕ} (θ : Θ) (u : (Fin N → ℤˣ) → ℝ)
    (P : Measure (Fin N → ℤˣ)) [IsProbabilityMeasure P],
      |Real.log (∫ σ, Real.exp (g θ (u σ)) ∂P) - Real.log (∫ σ, Real.exp (f θ (u σ)) ∂P)| ≤
        ∫ σ, φ θ (u σ) ∂P
  /-- The error of the value of a step path is at most the Gaussian mean of `φ`. -/
  ae_abs_stepPathRecursion_sub_le : ∀ᵐ θ ∂ν, ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
    |stepPathRecursion (g θ) 1 k ζ q - stepPathRecursion (f θ) 1 k ζ q| ≤
      ∫ y, φ θ y ∂gaussianReal 0 1

namespace IsIntegrableActivation

/-- Bounded activation functions satisfy the integrability conditions. -/
theorem of_abs_le [IsProbabilityMeasure ν] (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) : IsIntegrableActivation ν f where
  measurable := hf
  integrable := .of_bound hf.aestronglyMeasurable B (ae_of_all _ fun _ => hB _ _)
  ae_integrable_exp := ae_of_all _ fun θ => .of_bound
    hf.of_uncurry_left.exp.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (le_of_abs_le (hB θ y)))
  integrable_log := .of_bound
    (hf.exp.stronglyMeasurable.integral_prod_right').measurable.log.aestronglyMeasurable B
      (ae_of_all _ fun θ => abs_log_integral_exp_le_of_ae_abs_le hf.of_uncurry_left.aemeasurable
        (ae_of_all _ (hB θ)))

/-- For almost every type, the value of every step path lies between the mean of `f θ` and the
annealed value. -/
theorem ae_stepPathRecursion_mem_Icc [SFinite ν] (h : IsIntegrableActivation ν f) :
    ∀ᵐ θ ∂ν, ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      stepPathRecursion (f θ) 1 k ζ q ∈ Set.Icc (∫ y, f θ y ∂gaussianReal 0 1)
        (Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1)) := by
  filter_upwards [h.integrable.prod_right_ae, h.ae_integrable_exp] with θ h1 h2 k ζ q hq hq1
  simpa using stepPathRecursion_mem_Icc_of_integrable h.measurable.of_uncurry_left (T := 1)
    (by simpa using h1) (by simpa using h2) hq hq1

variable {k : ℕ} {ζ q : ℕ → ℝ}

/-- The value of a step path is an integrable function of the type. -/
theorem integrable_stepPathRecursion [SFinite ν] (h : IsIntegrableActivation ν f)
    (hq : IsStepPath k ζ q) (hq1 : q k ≤ 1) :
    Integrable (fun θ => stepPathRecursion (f θ) 1 k ζ q) ν := by
  refine (h.integrable.integral_prod_left.abs.add h.integrable_log.abs).mono'
    (measurable_stepPathRecursion_left h.measurable _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [h.ae_stepPathRecursion_mem_Icc] with θ hθ
  exact (abs_le_max_abs_abs (hθ k ζ q hq hq1).1 (hθ k ζ q hq hq1).2).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

/-- A lower bound of the first term of the variational formula for all step paths. -/
theorem mul_integral_le_mul_integral_stepPathRecursion [SFinite ν]
    (h : IsIntegrableActivation ν f) (hα : 0 ≤ α) (k : ℕ) (ζ q : ℕ → ℝ) (hq : IsStepPath k ζ q)
    (hq1 : q k ≤ 1) : α * ∫ θ, ∫ y, f θ y ∂gaussianReal 0 1 ∂ν ≤
      α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν :=
  mul_le_mul_of_nonneg_left (integral_mono_ae h.integrable.integral_prod_left
    (h.integrable_stepPathRecursion hq hq1)
    (h.ae_stepPathRecursion_mem_Icc.mono fun _ hθ => (hθ k ζ q hq hq1).1)) hα

/-- **The variational value is finite** under the integrability conditions: it is equal to the
infimum in `[-∞, ∞]`. -/
theorem coe_randomPerceptronParisiValue [SFinite ν] (h : IsIntegrableActivation ν f)
    (hα : 0 ≤ α) : (randomPerceptronParisiValue ν f α : EReal) =
      ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
        ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
          isingEntropy (stepPath k ζ q) :=
  coe_isingParisiValue (h.mul_integral_le_mul_integral_stepPathRecursion hα)

/-- **The quenched and the annealed bound of the variational value.** -/
theorem randomPerceptronParisiValue_mem_Icc [SFinite ν] (h : IsIntegrableActivation ν f)
    (hα : 0 ≤ α) : randomPerceptronParisiValue ν f α ∈
      Set.Icc (α * ∫ θ, ∫ y, f θ y ∂gaussianReal 0 1 ∂ν)
        (α * ∫ θ, Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1) ∂ν) := by
  simp only [← stepPathRecursion_zero_path]
  exact isingParisiValue_mem_Icc (h.mul_integral_le_mul_integral_stepPathRecursion hα)

end IsIntegrableActivation

namespace IsActivationReplacement

/-- **The error of the variational value** is at most `α 𝔼 φ`. -/
theorem abs_randomPerceptronParisiValue_sub_le [SFinite ν] (h : IsActivationReplacement ν f g φ)
    (hf : IsIntegrableActivation ν f) (hg : IsIntegrableActivation ν g) (hα : 0 ≤ α) :
    |randomPerceptronParisiValue ν g α - randomPerceptronParisiValue ν f α| ≤
      α * ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) := by
  have key (k : ℕ) (ζ q : ℕ → ℝ) (hq : IsStepPath k ζ q) (hq1 : q k ≤ 1) :
      |α * ∫ θ, stepPathRecursion (g θ) 1 k ζ q ∂ν - α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν| ≤
        α * ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hα, integral_prod _ h.integrable,
      ← integral_sub (hg.integrable_stepPathRecursion hq hq1)
        (hf.integrable_stepPathRecursion hq hq1)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) h.integrable.integral_prod_left
        (h.ae_abs_stepPathRecursion_sub_le.mono fun θ hθ => hθ k ζ q hq hq1))) hα
  have hF := hf.mul_integral_le_mul_integral_stepPathRecursion hα
  have hG := hg.mul_integral_le_mul_integral_stepPathRecursion hα
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (isingParisiValue_le_add hG hF fun k ζ q hq hq1 => by
      linarith [(abs_le.1 (key k ζ q hq hq1)).2]),
    sub_le_iff_le_add'.2 (isingParisiValue_le_add hF hG fun k ζ q hq hq1 => by
      linarith [(abs_le.1 (key k ζ q hq hq1)).1])⟩

/-- **The error of the free energy** with `M` patterns is at most a random variable with a mean of
at most `M 𝔼 φ`. -/
theorem exists_integrable_abs_isingPatternFreeEnergy_sub_le [IsProbabilityMeasure ν]
    (h : IsActivationReplacement ν f g φ) (hf : Measurable (uncurry f))
    (hg : Measurable (uncurry g)) {N : ℕ} (hN : N ≠ 0) (M : ℕ) :
    ∃ Ψ : (Fin M → Θ × (Fin N → ℝ)) → ℝ,
      Integrable Ψ (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∧
      (∀ x, |isingPatternFreeEnergy typedEnergy[N, g] x -
        isingPatternFreeEnergy typedEnergy[N, f] x| ≤ Ψ x) ∧
      ∫ x, Ψ x ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤
        M * ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) := by
  have hmp (σ : Fin N → ℤˣ) := (MeasurePreserving.id ν).prod (measurePreserving_patternField hN σ)
  have key := exists_integrable_abs_log_sum_exp_sub_le
    (μ := fun _ : Fin M => typedPatternLaw[ν, N])
    (g := fun _ (σ : Fin N → ℤˣ) x => typedEnergy[N, f] σ x)
    (g' := fun _ σ x => typedEnergy[N, g] σ x) (fun _ σ => measurable_typedEnergy hf σ)
    (fun _ σ => measurable_typedEnergy hg σ) (φ := fun _ σ x => typedEnergy[N, φ] σ x)
    (fun _ _ _ => h.nonneg _ _)
    (fun _ σ => (hmp σ).integrable_comp_of_integrable h.integrable)
    (δ := fun _ => ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)))
    (fun _ σ => ((hmp σ).integral_comp_of_aestronglyMeasurable h.integrable.1).le)
    (fun _ x P _ => h.abs_log_integral_exp_sub_le x.1 (fun σ => patternField[N, σ, x.2]) P)
    fun _ => -Real.log (2 ^ N)
  simp only [isingPatternFreeEnergy_eq_log_sum_exp]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using key

end IsActivationReplacement

/-- **Replacement of a bounded activation function.** If `|f|, |g| ≤ B`, then `f` can be replaced by
`g` with the error function `exp (2 B) |f - g|`. -/
theorem isActivationReplacement_of_abs_le [IsProbabilityMeasure ν] (hf : Measurable (uncurry f))
    (hg : Measurable (uncurry g)) (hfB : ∀ θ x, |f θ x| ≤ B) (hgB : ∀ θ x, |g θ x| ≤ B) :
    IsActivationReplacement ν f g fun θ y => Real.exp (2 * B) * |f θ y - g θ y| := by
  have hexp (F G : ℝ) (hF : |F| ≤ B) :
      Real.exp B * (Real.exp F - Real.exp (min F G)) ≤ Real.exp (2 * B) * |F - G| :=
    Real.exp_mul_exp_sub_exp_le (min_le_left _ _) hF (sub_min_le_abs_sub _ _)
  have hm (θ : Θ) (y : ℝ) : -B ≤ min (f θ y) (g θ y) :=
    le_min (neg_le_of_abs_le (hfB θ y)) (neg_le_of_abs_le (hgB θ y))
  refine ⟨fun _ _ => by positivity, ?_, fun {N} θ u P _ => ?_, ae_of_all _ fun θ k ζ q hq hq1 => ?_⟩
  · refine .of_bound
      ((continuous_abs.measurable.comp (hf.sub hg)).const_mul _).aestronglyMeasurable
      (Real.exp (2 * B) * (B + B)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by simp only [uncurry]; positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hfB _ _) (hgB _ _)))
      (Real.exp_pos _).le
  · have h1 := log_integral_exp_sub_mem_Icc_of_le (μ := P) (f := fun σ => f θ (u σ))
      (g := fun σ => min (f θ (u σ)) (g θ (u σ))) Measurable.of_discrete.aemeasurable .of_finite
      (fun _ => hm _ _) fun _ => min_le_left _ _
    have h2 := log_integral_exp_sub_mem_Icc_of_le (μ := P) (f := fun σ => g θ (u σ))
      (g := fun σ => min (f θ (u σ)) (g θ (u σ))) Measurable.of_discrete.aemeasurable .of_finite
      (fun _ => hm _ _) fun _ => min_le_right _ _
    rw [← integral_const_mul] at h1 h2
    have h3 := integral_mono (μ := P) .of_finite .of_finite fun σ =>
      hexp (f θ (u σ)) (g θ (u σ)) (hfB _ _)
    have h4 := integral_mono (μ := P) .of_finite .of_finite fun σ =>
      hexp (g θ (u σ)) (f θ (u σ)) (hgB _ _)
    simp only [min_comm (g θ _), abs_sub_comm (g θ _)] at h4
    exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  · rw [integral_const_mul]
    simpa only [Real.sqrt_one, one_mul] using abs_stepPathRecursion_sub_le_of_abs_le
      hf.of_uncurry_left hg.of_uncurry_left (hfB θ) (hgB θ) hq hq1

/-- **Bounded activation functions are enough** if `exp f θ (G)` is integrable over `(θ, G)`: the
function `f` is replaced by `min (max f (-J)) K` for large `J` and `K`. -/
theorem exists_replacement_bounded [IsProbabilityMeasure ν] (hf : IsIntegrableActivation ν f)
    (he : Integrable (fun z => Real.exp (uncurry f z)) (ν.prod (gaussianReal 0 1)))
    (hδ : 0 < δ) :
    ∃ (g φ : Θ → ℝ → ℝ) (C : ℝ), Measurable (uncurry g) ∧ (∀ θ x, |g θ x| ≤ C) ∧
      IsActivationReplacement ν f g φ ∧ ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) ≤ δ := by
  -- the lower truncation
  obtain ⟨J, hJ, hJ0⟩ := (((tendsto_integral_max_neg_sub_atTop
    hf.integrable).eventually_le_const (half_pos hδ)).and (eventually_ge_atTop 0)).exists
  let u (θ : Θ) (y : ℝ) : ℝ := max (f θ y) (-J)
  have hum : Measurable (uncurry u) := hf.measurable.max measurable_const
  obtain ⟨hui, hue⟩ := integrable_max_and_integrable_exp_max hf.integrable he (-J)
  -- the upper truncation
  obtain ⟨K, hK, hK0⟩ := ((((tendsto_integral_exp_sub_exp_min_atTop hum.aemeasurable
    hue).const_mul (Real.exp J)).eventually_le_const (u := δ / 2) (by simpa using hδ)).and
      (eventually_ge_atTop 0)).exists
  let g (θ : Θ) (y : ℝ) : ℝ := min (u θ y) K
  have hgm : Measurable (uncurry g) := hum.min measurable_const
  have hgu (θ : Θ) (y : ℝ) : g θ y ≤ u θ y := min_le_left _ _
  have hgJ (θ : Θ) (y : ℝ) : -J ≤ g θ y := le_min (le_max_right _ _) (by linarith)
  have hgC (θ : Θ) (y : ℝ) : |g θ y| ≤ J + K :=
    abs_le.2 ⟨by linarith [hgJ θ y], by linarith [min_le_right (u θ y) K]⟩
  have hge : Integrable (fun z => Real.exp (uncurry g z)) (ν.prod (gaussianReal 0 1)) :=
    hue.mono' hgm.exp.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hgu _ _))
  let φ (θ : Θ) (y : ℝ) : ℝ := max (-J - f θ y) 0 +
    Real.exp J * (Real.exp (u θ y) - Real.exp (g θ y))
  have hri : Integrable (fun z => max (-J - uncurry f z) 0) (ν.prod (gaussianReal 0 1)) :=
    ((integrable_const _).sub hf.integrable).sup (integrable_const 0)
  have hφi : Integrable (uncurry φ) (ν.prod (gaussianReal 0 1)) :=
    hri.add ((hue.sub hge).const_mul _)
  refine ⟨g, φ, J + K, hgm, hgC, ⟨fun θ y => add_nonneg (le_max_right _ _)
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_exp.2 (hgu θ y)))), hφi,
      fun {N} θ v P _ => ?_, ?_⟩, ?_⟩
  · have h1 := log_integral_exp_max_sub_mem_Icc (μ := P) (f := fun σ => f θ (v σ))
      Measurable.of_discrete.aemeasurable (J := J) .of_finite .of_finite
    have h2 := log_integral_exp_sub_mem_Icc_of_le (μ := P) (f := fun σ => u θ (v σ))
      (g := fun σ => g θ (v σ)) Measurable.of_discrete.aemeasurable .of_finite
      (fun _ => hgJ _ _) fun _ => hgu _ _
    rw [integral_add .of_finite .of_finite, integral_const_mul, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · filter_upwards [hf.integrable.prod_right_ae, hf.ae_integrable_exp] with θ h1 h2 k ζ q hq hq1
    have h5 := abs_stepPathRecursion_truncation_sub_le (hf.measurable.of_uncurry_left (x := θ))
      (T := 1) (by simpa using h1) (by simpa using h2) (J := J) (K := K) (by linarith) hq hq1
    obtain ⟨-, h4⟩ := integrable_max_and_integrable_exp_max h1 h2 (-J)
    have h6 : Integrable (fun y => Real.exp (g θ y)) (gaussianReal 0 1) :=
      h4.mono' hgm.of_uncurry_left.exp.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hgu _ _))
    simp only [Real.sqrt_one, one_mul, ← integral_const_mul (Real.exp J)] at h5
    exact h5.trans_eq (integral_add (((integrable_const _).sub h1).sup (integrable_const 0))
      ((h4.sub h6).const_mul _)).symm
  · refine (integral_add hri ((hue.sub hge).const_mul (Real.exp J))).trans_le ?_
    rw [integral_const_mul]
    exact (add_le_add hJ hK).trans_eq (add_halves δ)

/-- The logarithm of an exponential mean is controlled by the mean of `|F|`, by the exponential mean
divided by a number `c > 0`, and by `|log c|`. The bound is an average, for every law `P`. -/
theorem abs_log_integral_exp_le_integral_add_div {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : Measure S) [IsProbabilityMeasure P] (F : S → ℝ) {c : ℝ}
    (hc : 0 < c) : |Real.log (∫ s, Real.exp (F s) ∂P)| ≤
      ∫ s, (|F s| + Real.exp (F s) / c + |Real.log c|) ∂P := by
  have hz : 0 < ∫ s, Real.exp (F s) ∂P := integral_exp_pos .of_finite
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_div,
    integral_const, probReal_univ, one_smul]
  have h1 : -∫ s, |F s| ∂P ≤ Real.log (∫ s, Real.exp (F s) ∂P) :=
    (neg_le_of_abs_le abs_integral_le_integral_abs).trans
      (integral_le_log_integral_exp .of_finite .of_finite)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hz hc)
  rw [Real.log_div hz.ne' hc.ne'] at h2
  have h3 : 0 ≤ ∫ s, |F s| ∂P := integral_nonneg fun _ => abs_nonneg _
  have h4 := (div_pos hz hc).le
  exact abs_le.2 ⟨by linarith [abs_nonneg (Real.log c)], by linarith [le_abs_self (Real.log c)]⟩

namespace IsIntegrableActivation

/-- The activation functions of the types outside a measurable set can be replaced by `0`. -/
theorem ite_mem (hf : IsIntegrableActivation ν f) {A : Set Θ}
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    IsIntegrableActivation ν fun θ y => if θ ∈ A then f θ y else 0 := by
  have hgm : Measurable (uncurry fun θ y => if θ ∈ A then f θ y else 0) :=
    Measurable.ite (measurable_fst hA) hf.measurable measurable_const
  refine ⟨hgm, ?_, ?_, ?_⟩
  · refine hf.integrable.abs.mono' hgm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases h : z.1 ∈ A <;> simp [uncurry, h]
  · filter_upwards [hf.ae_integrable_exp] with θ hθ
    by_cases h : θ ∈ A <;> simp [h, hθ]
  · refine hf.integrable_log.abs.mono' (hgm.exp.stronglyMeasurable.integral_prod_right'
      (ν := gaussianReal 0 1)).measurable.log.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    by_cases h : θ ∈ A <;> simp [h]

/-- The exponential mean of `f θ` is the value of a positive measurable function for almost every
type. -/
theorem exists_measurable_pos_ae_eq (hf : IsIntegrableActivation ν f) :
    ∃ c : Θ → ℝ, Measurable c ∧ (∀ θ, 0 < c θ) ∧
      ∀ᵐ θ ∂ν, c θ = ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1 := by
  classical
  have hm : Measurable fun θ => ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1 :=
    (hf.measurable.exp.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨fun θ => if 0 < ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1 then
    ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1 else 1,
    Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const, fun θ => ?_,
    hf.ae_integrable_exp.mono fun θ hθ => ite_eq_left (integral_exp_pos hθ)⟩
  by_cases h : 0 < ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1 <;> simp [h]

variable {c : Θ → ℝ}

/-- The error function for the replacement of `f` by `0` is integrable, and its Gaussian mean is
`𝔼 |f θ (G)| + 1 + |log c θ|`, where `c θ` is the exponential mean of `f θ`. -/
theorem integrable_abs_add_div_add [IsProbabilityMeasure ν] (hf : IsIntegrableActivation ν f)
    (hcm : Measurable c) (hc : ∀ θ, 0 < c θ)
    (hcc : ∀ᵐ θ ∂ν, c θ = ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1) :
    Integrable (uncurry fun θ y => |f θ y| + Real.exp (f θ y) / c θ + |Real.log (c θ)|)
        (ν.prod (gaussianReal 0 1)) ∧
      ∀ᵐ θ ∂ν, ∫ y, (|f θ y| + Real.exp (f θ y) / c θ + |Real.log (c θ)|) ∂gaussianReal 0 1 =
        ∫ y, |f θ y| ∂gaussianReal 0 1 + 1 + |Real.log (c θ)| := by
  have hone : ∀ᵐ θ ∂ν, ∫ y, Real.exp (f θ y) / c θ ∂gaussianReal 0 1 = 1 := by
    filter_upwards [hcc] with θ hθ
    rw [integral_div, ← hθ, div_self (hc θ).ne']
  have hlog : Integrable (fun θ => |Real.log (c θ)|) ν :=
    (hf.integrable_log.congr (hcc.mono fun θ hθ => (congrArg Real.log hθ).symm)).abs
  have hm : Measurable fun z : Θ × ℝ => Real.exp (f z.1 z.2) / c z.1 :=
    hf.measurable.exp.div (hcm.comp measurable_fst)
  have hdiv : Integrable (fun z : Θ × ℝ => Real.exp (f z.1 z.2) / c z.1)
      (ν.prod (gaussianReal 0 1)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨hf.ae_integrable_exp.mono fun θ hθ => hθ.div_const (c θ), ?_⟩
    refine (integrable_const (1 : ℝ)).congr (hone.mono fun θ hθ => ?_)
    simp only [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (hc θ).le), hθ]
  refine ⟨(hf.integrable.abs.add hdiv).add (hlog.comp_fst _), ?_⟩
  filter_upwards [hf.integrable.prod_right_ae, hf.ae_integrable_exp, hone] with θ h1 h2 h3
  have h1 : Integrable (f θ) (gaussianReal 0 1) := h1
  refine (integral_add (h1.abs.add (h2.div_const (c θ))) (integrable_const _)).trans ?_
  rw [integral_add' h1.abs (h2.div_const (c θ)), h3, integral_const, probReal_univ, one_smul]

/-- For almost every type, the value of every step path is at most `𝔼 |f θ (G)| + |log c θ|` in
absolute value, where `c θ` is the exponential mean of `f θ`. -/
theorem ae_abs_stepPathRecursion_le [SFinite ν] (hf : IsIntegrableActivation ν f)
    (hcc : ∀ᵐ θ ∂ν, c θ = ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1) :
    ∀ᵐ θ ∂ν, ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      |stepPathRecursion (f θ) 1 k ζ q| ≤
        ∫ y, |f θ y| ∂gaussianReal 0 1 + |Real.log (c θ)| := by
  filter_upwards [hf.ae_stepPathRecursion_mem_Icc, hcc] with θ h1 h2 k ζ q hq hq1
  rw [h2]
  exact ((abs_le_max_abs_abs (h1 k ζ q hq hq1).1 (h1 k ζ q hq hq1).2).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (add_le_add_left abs_integral_le_integral_abs _)

/-- **Types with a large annealed value can be neglected.** Under the integrability conditions, `f`
can be replaced by `0` for the types with a large annealed value. Then `exp g θ (G)` is integrable
over the type and the field. -/
theorem exists_replacement_integrable_exp [IsProbabilityMeasure ν]
    (hf : IsIntegrableActivation ν f) (hδ : 0 < δ) :
    ∃ g φ : Θ → ℝ → ℝ, IsIntegrableActivation ν g ∧
      Integrable (fun z => Real.exp (uncurry g z)) (ν.prod (gaussianReal 0 1)) ∧
      IsActivationReplacement ν f g φ ∧ ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) ≤ δ := by
  classical
  obtain ⟨c, hcm, hc, hcc⟩ := hf.exists_measurable_pos_ae_eq
  let φ₀ (θ : Θ) (y : ℝ) : ℝ := |f θ y| + Real.exp (f θ y) / c θ + |Real.log (c θ)|
  have hφ₀ (θ : Θ) (y : ℝ) : 0 ≤ φ₀ θ y := by have := hc θ; positivity
  obtain ⟨hφ₀i, hφ₀e⟩ := hf.integrable_abs_add_div_add hcm hc hcc
  obtain ⟨n, hn⟩ := (((hφ₀i.tendsto_integral_indicator_lt_atTop fun r : ℝ =>
    measurableSet_lt measurable_const (hcm.comp measurable_fst)).comp
      tendsto_natCast_atTop_atTop).eventually_le_const hδ).exists
  have hA : MeasurableSet {θ | c θ ≤ n} := measurableSet_le hcm measurable_const
  have hg := hf.ite_mem hA
  simp only [Set.mem_ofPred_eq] at hg
  let φ (θ : Θ) (y : ℝ) : ℝ := if c θ ≤ n then 0 else φ₀ θ y
  have hφe : uncurry φ = {z : Θ × ℝ | (n : ℝ) < c z.1}.indicator (uncurry φ₀) := by
    funext z
    by_cases h : c z.1 ≤ n <;> simp [φ, uncurry, h, Set.indicator, ← not_le]
  refine ⟨_, φ, hg, ?_, ⟨fun θ y => ?_, hφe ▸ hφ₀i.indicator
    (measurableSet_lt measurable_const (hcm.comp measurable_fst)), fun {N} θ u P _ => ?_, ?_⟩,
      hφe ▸ hn⟩
  · refine (integrable_prod_iff hg.measurable.exp.aestronglyMeasurable).2
      ⟨hg.ae_integrable_exp, .of_bound
        (hg.measurable.exp.norm.stronglyMeasurable.integral_prod_right'
          (ν := gaussianReal 0 1)).aestronglyMeasurable (max n 1) ?_⟩
    filter_upwards [hcc] with θ hθ
    simp only [uncurry_apply_pair, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    by_cases h : c θ ≤ n
    · simp only [h, ite_true, ← hθ]
      exact h.trans (le_max_left _ _)
    · simp [h]
  · by_cases h : c θ ≤ n <;> simp only [φ, h, ite_true, ite_false, le_refl, hφ₀]
  · by_cases h : c θ ≤ n
    · simp [φ, h]
    · simp only [φ, h, ite_false, Real.exp_zero, integral_const, probReal_univ, one_smul,
        Real.log_one, zero_sub, abs_neg]
      exact abs_log_integral_exp_le_integral_add_div P (fun σ => f θ (u σ)) (hc θ)
  · filter_upwards [hf.ae_abs_stepPathRecursion_le hcc, hφ₀e] with θ h1 h2 k ζ q hq hq1
    by_cases h : c θ ≤ n
    · simp [φ, h]
    · have h3 : stepPathRecursion (fun _ => 0) 1 k ζ q = 0 := by
        simpa using stepPathRecursion_mem_Icc_of_integrable (f := fun _ => 0) measurable_const
          (T := 1) (integrable_const _) (integrable_const _) hq hq1
      simp only [φ, h, ite_false, h3, zero_sub, abs_neg]
      exact ((h1 k ζ q hq hq1).trans (by linarith)).trans_eq h2.symm

end IsIntegrableActivation

end SpinGlasses
