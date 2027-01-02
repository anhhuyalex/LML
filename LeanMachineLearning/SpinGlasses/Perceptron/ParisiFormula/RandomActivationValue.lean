/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableStepPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import TauCeti.Probability.Distributions.Chi.Gaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Algebra.Order.Group.AbsBetween
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The variational value for patterns with random activation functions

Suppose that every pattern of the Ising perceptron has its own random activation function `f θ`,
where the types `θ` are independent with a common law `ν`. In the variational formula, the value
`V(q)` of the recursion is then replaced by its mean `∫ θ, V_{f θ}(q) ∂ν` over the types. The value
of this formula is `SpinGlasses.randomPerceptronParisiValue ν f α`. For a constant family `f` it is
the value `SpinGlasses.perceptronParisiValue f α` of the perceptron with one activation function.

The integrability conditions for the Parisi formula are: `f θ (G)` is integrable over `(θ, G)`,
`exp f θ (G)` is integrable over `G` for almost every `θ`, and `log 𝔼_G exp f θ (G)` is integrable
over `θ`. Under these conditions the quenched and the annealed bounds of the variational value are
finite. No exponential moment over `θ` is needed.

## Main definitions

* `SpinGlasses.randomPerceptronParisiValue`: the variational value.
* `SpinGlasses.IsIntegrableActivation`: the integrability conditions.

## Main results

* `SpinGlasses.IsIntegrableActivation.of_abs_le`,
  `SpinGlasses.IsIntegrableActivation.of_abs_le_add_mul_abs`,
  `SpinGlasses.IsIntegrableActivation.of_lipschitzWith`,
  `SpinGlasses.IsIntegrableActivation.of_finite`: bounded functions, linear growth, a common
  Lipschitz constant, and finitely many functions of linear growth.
* `SpinGlasses.IsIntegrableActivation.coe_randomPerceptronParisiValue`: the variational value is
  finite, and it is the infimum in `[-∞, ∞]`.
* `SpinGlasses.randomPerceptronParisiValue_const`: the case of one activation function.
* `SpinGlasses.randomPerceptronParisiValue_map`: the value depends only on the law of `f θ`.
* `SpinGlasses.IsIntegrableActivation.isPathContinuous_integral_monotonePathRecursion`: the
  mean value is continuous along monotone paths.
* `SpinGlasses.IsIntegrableActivation.coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath`,
  `SpinGlasses.IsIntegrableActivation.coe_randomPerceptronParisiValue_eq_iInf_lt_one`: the
  variational value as an infimum over monotone paths, and over the step paths with values less than
  `1`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 2.
* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1: patterns
  with independent random Lipschitz activation functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set Function
open scoped NNReal

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ]

/-- **The variational value for patterns with random activation functions:** the infimum over step
paths `q` with values in `[0, 1]` of `α ∫ θ, V_{f θ}(q) ∂ν + S(q)`, where `ν` is the law of the type
`θ` of a pattern and `f θ` is the activation function of the type `θ`. -/
noncomputable def randomPerceptronParisiValue (ν : Measure Θ) (f : Θ → ℝ → ℝ) (α : ℝ) : ℝ :=
  isingParisiValue fun k ζ q => α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν

theorem randomPerceptronParisiValue_def (ν : Measure Θ) (f : Θ → ℝ → ℝ) (α : ℝ) :
    randomPerceptronParisiValue ν f α =
      isingParisiValue fun k ζ q => α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν := rfl

/-- **One activation function is the case of a constant family.** -/
theorem randomPerceptronParisiValue_const (ν : Measure Θ) [IsProbabilityMeasure ν] (f : ℝ → ℝ)
    (α : ℝ) : randomPerceptronParisiValue ν (fun _ => f) α = perceptronParisiValue f α := by
  simp only [randomPerceptronParisiValue_def, integral_const, probReal_univ, one_smul,
    perceptronParisiValue_def]

variable {ν : Measure Θ} {f : Θ → ℝ → ℝ} {B C α : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- The variational value depends only on the law of the activation function: it does not change if
the type `θ` is replaced by a label `τ θ`, and the activation function depends only on the label. -/
theorem randomPerceptronParisiValue_map {T : Type*} [MeasurableSpace T] {τ : Θ → T}
    (hτ : Measurable τ) {g : T → ℝ → ℝ} (hg : Measurable (uncurry g)) (α : ℝ) :
    randomPerceptronParisiValue (ν.map τ) g α =
      randomPerceptronParisiValue ν (fun θ => g (τ θ)) α := by
  simp only [randomPerceptronParisiValue_def]
  congr! 5
  exact integral_map hτ.aemeasurable
    (measurable_stepPathRecursion_left hg _ _ _ _).aestronglyMeasurable

/-- A multiple of the measure of the types gives the same value as the multiple of the density. So
`randomPerceptronParisiValue μ f 1` is the value for patterns with the density `μ` over the
types. -/
theorem randomPerceptronParisiValue_smul_measure (ν : Measure Θ) (f : Θ → ℝ → ℝ) (c : ENNReal)
    (α : ℝ) : randomPerceptronParisiValue (c • ν) f α =
      randomPerceptronParisiValue ν f (α * c.toReal) := by
  simp only [randomPerceptronParisiValue_def, integral_smul_measure, smul_eq_mul, mul_assoc]

/-! ### The integrability conditions -/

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

namespace IsIntegrableActivation

/-- The integrability conditions depend on the activation function only for almost every type. -/
theorem congr_ae (hf : IsIntegrableActivation ν f)
    {g : Θ → ℝ → ℝ}
    (hg : Measurable (uncurry g)) (h : ∀ᵐ θ ∂ν, f θ = g θ) : IsIntegrableActivation ν g where
  measurable := hg
  integrable := hf.integrable.congr
    ((Measure.quasiMeasurePreserving_fst.ae h).mono fun z hz => congrFun hz z.2)
  ae_integrable_exp := by
    filter_upwards [hf.ae_integrable_exp, h] with θ h1 h2
    exact h2 ▸ h1
  integrable_log := hf.integrable_log.congr (h.mono fun θ hθ => by simp only [hθ])

/-- The integrability conditions for a sum of two measures. -/
theorem add_measure [SFinite ν] {ν' : Measure Θ} [SFinite ν']
    (h : IsIntegrableActivation ν f) (h' : IsIntegrableActivation ν' f) :
    IsIntegrableActivation (ν + ν') f where
  measurable := h.measurable
  integrable := by
    rw [Measure.add_prod]
    exact h.integrable.add_measure h'.integrable
  ae_integrable_exp := ae_add_measure_iff.2 ⟨h.ae_integrable_exp, h'.ae_integrable_exp⟩
  integrable_log := h.integrable_log.add_measure h'.integrable_log

/-- The integrability conditions for a finite multiple of the measure. -/
theorem smul_measure (h : IsIntegrableActivation ν f)
    {c : ENNReal} (hc : c ≠ ⊤) : IsIntegrableActivation (c • ν) f where
  measurable := h.measurable
  integrable := by
    rw [Measure.prod_smul_left]
    exact h.integrable.smul_measure hc
  ae_integrable_exp := Measure.ae_smul_measure h.ae_integrable_exp c
  integrable_log := h.integrable_log.smul_measure hc

/-- **An integrable upper bound of the annealed value is enough.** The lower bound is Jensen's
inequality: `log 𝔼_G exp f θ (G)` is at least `𝔼_G f θ (G)`, which is integrable over `θ`. -/
theorem of_log_integral_exp_le [SFinite ν] (hf : Measurable (uncurry f))
    (hi : Integrable (uncurry f) (ν.prod (gaussianReal 0 1)))
    (he : ∀ᵐ θ ∂ν, Integrable (fun y => Real.exp (f θ y)) (gaussianReal 0 1)) {b : Θ → ℝ}
    (hb : Integrable b ν)
    (hle : ∀ᵐ θ ∂ν, Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1) ≤ b θ) :
    IsIntegrableActivation ν f := by
  refine ⟨hf, hi, he, (hi.integral_prod_left.abs.add hb.abs).mono'
    (hf.exp.stronglyMeasurable.integral_prod_right'
      (ν := gaussianReal 0 1)).measurable.log.aestronglyMeasurable ?_⟩
  filter_upwards [hi.prod_right_ae, he, hle] with θ h1 h2 h3
  exact abs_le_abs_add_abs_of_le_of_le (integral_le_log_integral_exp h1 h2) h3

/-- **Activation functions with an upper bound** `b θ` that is integrable over the type satisfy the
integrability conditions, if they are integrable over the type and the field. -/
theorem of_le [SFinite ν] (hf : Measurable (uncurry f))
    (hi : Integrable (uncurry f) (ν.prod (gaussianReal 0 1))) {b : Θ → ℝ} (hb : Integrable b ν)
    (hle : ∀ᵐ θ ∂ν, ∀ y, f θ y ≤ b θ) : IsIntegrableActivation ν f := by
  have he {θ : Θ} (h : ∀ y, f θ y ≤ b θ) :
      Integrable (fun y => Real.exp (f θ y)) (gaussianReal 0 1) :=
    .of_bound hf.of_uncurry_left.exp.aestronglyMeasurable (Real.exp (b θ)) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (h y))
  refine of_log_integral_exp_le hf hi (hle.mono fun _ h => he h) hb (hle.mono fun θ h => ?_)
  rw [Real.log_le_iff_le_exp (integral_exp_pos (he h))]
  simpa using integral_mono (he h) (integrable_const _) fun y => Real.exp_le_exp.2 (h y)

/-- Bounded activation functions satisfy the integrability conditions. -/
theorem of_abs_le [IsFiniteMeasure ν] (hf : Measurable (uncurry f)) (hB : ∀ θ x, |f θ x| ≤ B) :
    IsIntegrableActivation ν f :=
  of_le hf (.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun _ => hB _ _)) (integrable_const B)
    (ae_of_all _ fun θ y => le_of_abs_le (hB θ y))

/-- The integrability conditions hold if `f θ (G)` and `exp f θ (G)` are integrable over the pair
`(θ, G)`. -/
theorem of_integrable_exp [SFinite ν] (hf : Measurable (uncurry f))
    (hi : Integrable (uncurry f) (ν.prod (gaussianReal 0 1)))
    (he : Integrable (fun z => Real.exp (uncurry f z)) (ν.prod (gaussianReal 0 1))) :
    IsIntegrableActivation ν f :=
  of_log_integral_exp_le hf hi he.prod_right_ae he.integral_prod_left
    (ae_of_all _ fun _ => Real.log_le_self (integral_nonneg fun _ => (Real.exp_pos _).le))

/-- The integrability conditions are preserved if a bounded function is added. -/
theorem add_of_abs_le [IsFiniteMeasure ν] (hf : IsIntegrableActivation ν f) {g : Θ → ℝ → ℝ}
    (hg : Measurable (uncurry g)) (hB : ∀ θ x, |g θ x| ≤ B) :
    IsIntegrableActivation ν fun θ x => f θ x + g θ x := by
  have hle (θ : Θ) (y : ℝ) : Real.exp (f θ y + g θ y) ≤ Real.exp (f θ y) * Real.exp B := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_of_abs_le (hB θ y))) (Real.exp_pos _).le
  have hm : Measurable (uncurry fun θ x => f θ x + g θ x) := hf.measurable.add hg
  have he {θ : Θ} (h : Integrable (fun y => Real.exp (f θ y)) (gaussianReal 0 1)) :
      Integrable (fun y => Real.exp (f θ y + g θ y)) (gaussianReal 0 1) :=
    (h.mul_const (Real.exp B)).mono' hm.of_uncurry_left.exp.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle θ y)
  refine of_log_integral_exp_le hm (hf.integrable.add (.of_bound hg.aestronglyMeasurable B
    (ae_of_all _ fun _ => hB _ _))) (hf.ae_integrable_exp.mono fun _ => he)
    (hf.integrable_log.add (integrable_const B)) (hf.ae_integrable_exp.mono fun θ h => ?_)
  refine (Real.log_le_log (integral_exp_pos (he h)) ((integral_mono (he h) (h.mul_const _)
    (hle θ)).trans_eq (integral_mul_const _ _))).trans_eq ?_
  rw [Real.log_mul (integral_exp_pos h).ne' (Real.exp_pos _).ne', Real.log_exp]
  rfl

/-- The integrability conditions are preserved if a multiple of a bounded function is added. -/
theorem add_const_mul [IsFiniteMeasure ν] (hf : IsIntegrableActivation ν f) {g : Θ → ℝ → ℝ}
    (hg : Measurable (uncurry g)) (hB : ∀ θ x, |g θ x| ≤ B) (c : ℝ) :
    IsIntegrableActivation ν fun θ x => f θ x + c * g θ x :=
  hf.add_of_abs_le (g := fun θ x => c * g θ x) (hg.const_mul c) fun θ x =>
    (abs_mul c _).trans_le (mul_le_mul_of_nonneg_left (hB θ x) (abs_nonneg c))

/-- **The case of linear growth.** Let `|f θ y| ≤ k θ + L θ |y|`, where `k` is integrable and `L` is
square integrable. Then the integrability conditions hold. A constant `L` is the case of a common
Lipschitz constant and an integrable value at `0`. -/
theorem of_abs_le_add_mul_abs [IsProbabilityMeasure ν] (hf : Measurable (uncurry f))
    {k L : Θ → ℝ} (hk : Integrable k ν) (hL : MemLp L 2 ν)
    (hfL : ∀ θ y, |f θ y| ≤ k θ + L θ * |y|) :
    IsIntegrableActivation ν f := by
  have hexp (θ : Θ) : Integrable (fun y => Real.exp (k θ + L θ * |y|)) (gaussianReal 0 1) := by
    simpa only [Real.exp_add] using (integrable_exp_mul_abs_gaussianReal (L θ)).const_mul _
  have hfθ (θ : Θ) : Integrable (fun y => Real.exp (f θ y)) (gaussianReal 0 1) :=
    (hexp θ).mono' hf.of_uncurry_left.exp.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (le_of_abs_le (hfL θ y)))
  have hbound : Integrable (fun z : Θ × ℝ => k z.1 + L z.1 * |z.2|) (ν.prod (gaussianReal 0 1)) :=
    (hk.comp_fst _).add ((hL.integrable one_le_two).mul_prod
      (TauCeti.Probability.integrable_abs_gaussianReal _ _))
  have hi : Integrable (uncurry f) (ν.prod (gaussianReal 0 1)) :=
    hbound.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => hfL z.1 z.2)
  refine of_log_integral_exp_le hf hi (ae_of_all _ hfθ) ((hk.add (hL.integrable_sq.div_const 2)).add
    (integrable_const (Real.log 2))) (ae_of_all _ fun θ => ?_)
  refine (Real.log_le_log (integral_exp_pos (hfθ θ)) ((integral_mono (hfθ θ) (hexp θ) fun y =>
    Real.exp_le_exp.2 (le_of_abs_le (hfL θ y))).trans ?_)).trans_eq
      (Real.log_exp (k θ + L θ ^ 2 / 2 + Real.log 2))
  simp only [Real.exp_add, integral_const_mul, Real.exp_log two_pos,
    TauCeti.Probability.integral_exp_mul_abs_gaussianReal, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_comm (Real.exp _) 2]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one _ _))
    two_pos.le

/-- **A common Lipschitz constant** and an integrable value at `0` imply the integrability
conditions. -/
theorem of_lipschitzWith [IsProbabilityMeasure ν] (hf : Measurable (uncurry f)) {K : ℝ≥0}
    (hK : ∀ θ, LipschitzWith K (f θ)) (h0 : Integrable (fun θ => f θ 0) ν) :
    IsIntegrableActivation ν f :=
  of_abs_le_add_mul_abs hf h0.abs (memLp_const (K : ℝ)) fun θ y => by
    have h := (hK θ).dist_le_mul y 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
    linarith [abs_sub_abs_le_abs_sub (f θ y) (f θ 0)]

/-- **Finitely many activation functions of linear growth** satisfy the integrability conditions. -/
theorem of_finite [Finite Θ] [MeasurableSingletonClass Θ] [IsFiniteMeasure ν]
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) : IsIntegrableActivation ν f := by
  have hm : Measurable (uncurry f) := measurable_from_prod_countable_right fun θ => (hf θ).1
  have h (θ : Θ) := integrable_and_integrable_exp_of_isBigO (hf θ).1 (hf θ).2
  exact ⟨hm, (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun θ => (h θ).1,
    .of_finite⟩, ae_of_all _ fun θ => (h θ).2, .of_finite⟩

/-- **A function of the type can be added.** If `f` satisfies the integrability conditions and `k`
is integrable, then `f θ y + k θ` satisfies them too. No exponential moment of `k` is needed. -/
theorem add_const (hf : IsIntegrableActivation ν f)
    {k : Θ → ℝ} (hkm : Measurable k) (hk : Integrable k ν) :
    IsIntegrableActivation ν fun θ y => f θ y + k θ where
  measurable := hf.measurable.add (hkm.comp measurable_fst)
  integrable := hf.integrable.add (hk.comp_fst _)
  ae_integrable_exp := hf.ae_integrable_exp.mono fun θ h => by
    simpa only [Real.exp_add] using h.mul_const _
  integrable_log := (hf.integrable_log.add hk).congr (hf.ae_integrable_exp.mono fun θ h => by
    simp only [Pi.add_apply, Real.exp_add, integral_mul_const]
    rw [Real.log_mul (integral_exp_pos h).ne' (Real.exp_ne_zero _), Real.log_exp])

/-- For almost every type, the value of every step path lies between the mean of `f θ` and the
annealed value. -/
theorem ae_stepPathRecursion_mem_Icc [SFinite ν] (h : IsIntegrableActivation ν f) :
    ∀ᵐ θ ∂ν, ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      stepPathRecursion (f θ) 1 k ζ q ∈ Set.Icc (∫ y, f θ y ∂gaussianReal 0 1)
        (Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1)) := by
  filter_upwards [h.integrable.prod_right_ae, h.ae_integrable_exp] with θ h1 h2 k ζ q hq hq1
  simpa using stepPathRecursion_mem_Icc_of_integrable h.measurable.of_uncurry_left (T := 1)
    (by simpa using h1) (by simpa using h2) hq hq1

/-- The value of a step path is an integrable function of the type. -/
theorem integrable_stepPathRecursion [SFinite ν] (h : IsIntegrableActivation ν f)
    (hq : IsStepPath k ζ q) (hq1 : q k ≤ 1) :
    Integrable (fun θ => stepPathRecursion (f θ) 1 k ζ q) ν := by
  refine (h.integrable.integral_prod_left.abs.add h.integrable_log.abs).mono'
    (measurable_stepPathRecursion_left h.measurable _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [h.ae_stepPathRecursion_mem_Icc] with θ hθ
  exact abs_le_abs_add_abs_of_le_of_le (hθ k ζ q hq hq1).1 (hθ k ζ q hq hq1).2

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

/-! ### Monotone paths -/

/-- The value of a monotone path is a measurable function of the type, if `f θ (√T G)` and
`exp f θ (√T G)` are integrable for almost every type. -/
theorem aestronglyMeasurable_monotonePathRecursion_left_of_integrable
    (hf : Measurable (Function.uncurry f)) {T : ℝ}
    (hi : ∀ᵐ θ ∂ν, Integrable (fun y => f θ (√T * y)) (gaussianReal 0 1) ∧
      Integrable (fun y => Real.exp (f θ (√T * y))) (gaussianReal 0 1)) {p : ℝ → ℝ}
    (hp : IsMonotonePath T p) :
    AEStronglyMeasurable (fun θ => monotonePathRecursion (f θ) T p) ν := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hp.exists_seq_isStepPath
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun _ =>
    (measurable_stepPathRecursion_left hf _ _ _ _).aestronglyMeasurable) (hi.mono fun θ hθ =>
      tendsto_stepPathRecursion_monotonePathRecursion_of_integrable (hf.of_uncurry_left (x := θ))
        hθ.1 hθ.2 hp (fun n => (hr n).1) (fun n => (hr n).2.1) hlr)

/-- The value of a monotone path is a measurable function of the type, for activation functions of
linear growth. -/
theorem aestronglyMeasurable_monotonePathRecursion_left (hf : Measurable (Function.uncurry f))
    (hO : ∀ᵐ θ ∂ν, f θ =O[⊤] fun x => 1 + |x|) {T : ℝ} {p : ℝ → ℝ} (hp : IsMonotonePath T p) :
    AEStronglyMeasurable (fun θ => monotonePathRecursion (f θ) T p) ν :=
  aestronglyMeasurable_monotonePathRecursion_left_of_integrable hf (hO.mono fun _ hθ =>
    integrable_mul_and_integrable_exp_of_isBigO hf.of_uncurry_left hθ √T) hp

namespace IsIntegrableActivation

variable [SFinite ν] (h : IsIntegrableActivation ν f)
include h

/-- For almost every type, `f θ (√1 G)` and `exp f θ (√1 G)` are integrable. This is the condition
for the recursion with the total variance `1`. -/
theorem ae_integrable_sqrt_one : ∀ᵐ θ ∂ν, Integrable (fun y => f θ (√1 * y)) (gaussianReal 0 1) ∧
    Integrable (fun y => Real.exp (f θ (√1 * y))) (gaussianReal 0 1) := by
  simp only [Real.sqrt_one, one_mul]
  exact h.integrable.prod_right_ae.and h.ae_integrable_exp

/-- For almost every type, the value of every monotone path lies between the mean of `f θ` and the
annealed value. -/
theorem ae_monotonePathRecursion_mem_Icc : ∀ᵐ θ ∂ν, ∀ q : ℝ → ℝ, IsMonotonePath 1 q →
    monotonePathRecursion (f θ) 1 q ∈ Set.Icc (∫ y, f θ y ∂gaussianReal 0 1)
      (Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1)) :=
  h.ae_integrable_sqrt_one.mono fun θ hθ q hq => by
    simpa using monotonePathRecursion_mem_Icc_of_integrable h.measurable.of_uncurry_left hθ.1 hθ.2
      hq

/-- The value of a monotone path is bounded by an integrable function of the type, which does not
depend on the path. -/
theorem ae_norm_monotonePathRecursion_le : ∀ᵐ θ ∂ν, ∀ q : ℝ → ℝ, IsMonotonePath 1 q →
    ‖monotonePathRecursion (f θ) 1 q‖ ≤ |∫ y, f θ y ∂gaussianReal 0 1| +
      |Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1)| :=
  h.ae_monotonePathRecursion_mem_Icc.mono fun _ hθ q hq =>
    abs_le_abs_add_abs_of_le_of_le (hθ q hq).1 (hθ q hq).2

/-- The value of a monotone path is an integrable function of the type. -/
theorem integrable_monotonePathRecursion {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    Integrable (fun θ => monotonePathRecursion (f θ) 1 p) ν :=
  (h.integrable.integral_prod_left.abs.add h.integrable_log.abs).mono'
    (aestronglyMeasurable_monotonePathRecursion_left_of_integrable h.measurable
      h.ae_integrable_sqrt_one hp)
    (h.ae_norm_monotonePathRecursion_le.mono fun _ hθ => hθ p hp)

/-- The mean value over the activation functions has a bound that does not depend on the path. -/
theorem abs_integral_monotonePathRecursion_le {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    |∫ θ, monotonePathRecursion (f θ) 1 p ∂ν| ≤ ∫ θ, (|∫ y, f θ y ∂gaussianReal 0 1| +
      |Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1)|) ∂ν :=
  norm_integral_le_of_norm_le (h.integrable.integral_prod_left.abs.add h.integrable_log.abs)
    (h.ae_norm_monotonePathRecursion_le.mono fun _ hθ => hθ p hp)

/-- The mean value of a monotone path is nondecreasing in the activation function. The activation
functions need to be ordered only for almost every type. -/
theorem integral_monotonePathRecursion_mono {g : Θ → ℝ → ℝ} (hg : IsIntegrableActivation ν g)
    (hle : ∀ᵐ θ ∂ν, ∀ y, f θ y ≤ g θ y) {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν ≤ ∫ θ, monotonePathRecursion (g θ) 1 p ∂ν := by
  refine integral_mono_ae (h.integrable_monotonePathRecursion hp)
    (hg.integrable_monotonePathRecursion hp) ?_
  filter_upwards [hle, h.ae_integrable_sqrt_one, hg.ae_integrable_sqrt_one] with θ h0 h1 h2
  exact monotonePathRecursion_le_monotonePathRecursion_of_integrable
    h.measurable.of_uncurry_left hg.measurable.of_uncurry_left h0 h1.1 h1.2 h2.1 h2.2 hp

/-- **The mean value over random activation functions is continuous along monotone paths,** under
the integrability conditions. -/
theorem isPathContinuous_integral_monotonePathRecursion :
    IsPathContinuous 1 fun p => ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν := fun _ _ hq hp hlim =>
  tendsto_integral_of_dominated_convergence (fun θ => |∫ y, f θ y ∂gaussianReal 0 1| +
      |Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1)|)
    (fun n => (h.integrable_monotonePathRecursion (hq n)).aestronglyMeasurable)
    (h.integrable.integral_prod_left.abs.add h.integrable_log.abs)
    (fun n => h.ae_norm_monotonePathRecursion_le.mono fun _ hθ => hθ _ (hq n))
    (h.ae_integrable_sqrt_one.mono fun _ hθ =>
      isPathContinuous_monotonePathRecursion_of_integrable h.measurable.of_uncurry_left hθ.1 hθ.2
        hq hp hlim)

/-- The mean value of a step path is the mean value of the corresponding monotone path. -/
theorem integral_monotonePathRecursion_stepPath (hq : IsStepPath k ζ q) (hq1 : q k ≤ 1) :
    ∫ θ, monotonePathRecursion (f θ) 1 (stepPath k ζ q) ∂ν =
      ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν :=
  integral_congr_ae (h.ae_integrable_sqrt_one.mono fun _ hθ =>
    monotonePathRecursion_stepPath_of_integrable h.measurable.of_uncurry_left hθ.1 hθ.2 hq hq1)

/-- **The variational value is the infimum over monotone paths,** in `[-∞, ∞]`. -/
theorem coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath (hα : 0 ≤ α) :
    (randomPerceptronParisiValue ν f α : EReal) = ⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν : ℝ) : EReal) + isingEntropy q :=
  (h.coe_randomPerceptronParisiValue hα).trans
    ((h.isPathContinuous_integral_monotonePathRecursion.const_mul
      α).iInf_isStepPath_eq_iInf_isMonotonePath isingFieldFunctional fun _ _ _ hq hq1 => by
        rw [h.integral_monotonePathRecursion_stepPath hq hq1])

/-- **The variational value is the infimum over step paths with the largest value less than `1`,**
in `[-∞, ∞]`. -/
theorem coe_randomPerceptronParisiValue_eq_iInf_lt_one (hα : 0 ≤ α) :
    (randomPerceptronParisiValue ν f α : EReal) =
      ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
        ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
          isingEntropy (stepPath k ζ q) :=
  (h.coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath hα).trans
    ((h.isPathContinuous_integral_monotonePathRecursion.const_mul
      α).iInf_isStepPath_lt_one_eq_iInf_isMonotonePath isingFieldFunctional fun _ _ _ hq hq1 => by
        rw [h.integral_monotonePathRecursion_stepPath hq hq1]).symm

/-- **The variational value is at most the value of the functional at any monotone path.** -/
theorem randomPerceptronParisiValue_le_add_isingEntropy (hα : 0 ≤ α) {p : ℝ → ℝ}
    (hp : IsMonotonePath 1 p) : (randomPerceptronParisiValue ν f α : EReal) ≤
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p :=
  (h.coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath hα).trans_le (iInf₂_le p hp)

end IsIntegrableActivation

/-! ### Uniformly bounded activation functions -/

/-- A common bound of the activation functions is a bound of the mean value of every path. -/
theorem abs_integral_stepPathRecursion_le [IsProbabilityMeasure ν] (hf : ∀ θ, Measurable (f θ))
    (hC : ∀ θ x, |f θ x| ≤ C) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    |∫ θ, stepPathRecursion (f θ) T k ζ q ∂ν| ≤ C := by
  exact norm_integral_le_of_ae_norm_le (μ := ν)
    (f := fun θ => stepPathRecursion (f θ) T k ζ q)
    (ae_of_all _ fun θ => abs_stepPathRecursion_le (hf θ) (hC θ) T k ζ q)

/-- **A common bound of the activation functions** gives a bound of the variational value. -/
theorem abs_randomPerceptronParisiValue_le [IsProbabilityMeasure ν] (hf : ∀ θ, Measurable (f θ))
    (hC : ∀ θ x, |f θ x| ≤ C) (hα : 0 ≤ α) : |randomPerceptronParisiValue ν f α| ≤ α * C := by
  have hV (k : ℕ) (ζ q : ℕ → ℝ) := abs_le.1 (abs_integral_stepPathRecursion_le (ν := ν) hf hC 1 k ζ
      q)
  have h := isingParisiValue_mem_Icc (c := α * -C)
    (V := fun k ζ q => α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν)
    fun k ζ q _ _ => mul_le_mul_of_nonneg_left (hV k ζ q).1 hα
  rw [← randomPerceptronParisiValue_def, mul_neg] at h
  exact abs_le.2 ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hV _ _ _).2 hα)⟩

/-- **The mean value over random activation functions is continuous** along monotone paths, for
uniformly bounded activation functions. -/
theorem isPathContinuous_integral_monotonePathRecursion [IsProbabilityMeasure ν]
    (hf : Measurable (Function.uncurry f)) (hC : ∀ θ x, |f θ x| ≤ C) :
    IsPathContinuous 1 fun p => ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν :=
  (IsIntegrableActivation.of_abs_le hf hC).isPathContinuous_integral_monotonePathRecursion

section Bounded

variable [IsFiniteMeasure ν] (hf : Measurable (Function.uncurry f)) (hC : ∀ θ x, |f θ x| ≤ C)
include hf hC

/-- The value of a path is an integrable function of the type. -/
theorem integrable_stepPathRecursion_left (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    Integrable (fun θ => stepPathRecursion (f θ) T k ζ q) ν :=
  .of_bound (measurable_stepPathRecursion_left hf T k ζ q).aestronglyMeasurable C
    (ae_of_all _ fun θ => abs_stepPathRecursion_le hf.of_uncurry_left (hC θ) T k ζ q)

/-- The value of a monotone path is an integrable function of the type. -/
theorem integrable_monotonePathRecursion_left {T : ℝ} {p : ℝ → ℝ} (hp : IsMonotonePath T p) :
    Integrable (fun θ => monotonePathRecursion (f θ) T p) ν :=
  .of_bound (aestronglyMeasurable_monotonePathRecursion_left hf
      (ae_of_all _ fun θ => isBigO_one_add_abs_of_forall_abs_le (hC θ)) hp) C
    (ae_of_all _ fun θ => abs_monotonePathRecursion_le hf.of_uncurry_left (hC θ) hp)

/-- **The tail order at the nodes** for the mean over the types: if a monotone path has
tail integrals at least those of a step path at the nodes of its partition, then the mean value at
the monotone path is at most the mean value at the step path. -/
theorem integral_monotonePathRecursion_le_of_forall_node {T : ℝ} (h : IsStepPath k ζ q)
    (hT : q k ≤ T) {p : ℝ → ℝ} (hp : IsMonotonePath T p)
    (hle : ∀ j ≤ k, ∫ u in ζ j..1, stepPath k ζ q u ≤ ∫ u in ζ j..1, p u) :
    ∫ θ, monotonePathRecursion (f θ) T p ∂ν ≤ ∫ θ, stepPathRecursion (f θ) T k ζ q ∂ν :=
  integral_mono (integrable_monotonePathRecursion_left hf hC hp)
    (integrable_stepPathRecursion_left hf hC T k ζ q) fun θ =>
      have hi := integrable_mul_and_integrable_exp_of_isBigO hf.of_uncurry_left
        (isBigO_one_add_abs_of_forall_abs_le (hC θ)) √T
      monotonePathRecursion_le_stepPathRecursion_of_forall_node hf.of_uncurry_left hi.1 hi.2 h hT
        hp hle

end Bounded

end SpinGlasses
