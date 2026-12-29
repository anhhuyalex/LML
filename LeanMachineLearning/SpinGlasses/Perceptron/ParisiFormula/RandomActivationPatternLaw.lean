/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpTruncation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.TailSetIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawExponentialMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# Random activation functions and patterns of a general law

Every pattern of the Ising perceptron has an independent random type `θ` with the law `ν` and the
activation function `f θ`. The entries of the patterns are independent with a common law `μ` of mean
`0` and variance `1`. The free energy per spin has the same limit as for Gaussian entries, in two
cases: `f` is bounded and `μ` has a finite third moment, or `|f θ y| ≤ k θ + L |y|` with an
integrable `k` and `exp (t |x|)` is `μ`-integrable for one `t > 0`. In both cases `f θ` has to be
continuous at almost every point for the Gaussian law.

In the second case `f θ` is replaced by `0` for the types with a large `k θ`, and it is truncated
for the other types. The error for one pattern is an average over the configurations, so its mean
does not depend on the number of configurations.

## Main results

* `SpinGlasses.tendsto_integral_abs_isingPatternFreeEnergy_sub_of_moments`: bounded activation
  functions.
* `SpinGlasses.IsIntegrableActivation.abs_randomPerceptronParisiValue_sub_le`: the variational
  values of two activation functions differ by at most `α 𝔼 φ`, if `φ` controls the error for one
  pattern.
* `SpinGlasses.tendsto_isingPatternFreeEnergy_of_exp_moment`: activation functions of linear growth.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.5: one bounded
  activation function and patterns with random signs.
* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1: random
  Lipschitz activation functions and Gaussian patterns.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {f g φ : Θ → ℝ → ℝ} {α K : ℝ} {M : ℕ → ℕ}

/-- **The Parisi formula for bounded random activation functions and patterns of a general law.**
The entries of the patterns are independent with mean `0`, variance `1` and a finite third moment.
Every pattern has an independent type `θ` with the law `ν` and the activation function `f θ`. The
family `f` is bounded and jointly measurable, and for almost every `θ` the function `f θ` is
continuous at almost every point for the Gaussian law. If `M N / N → α` with `α ≥ 0`, then the free
energy per spin converges in `L¹` to the variational value, which is the one for Gaussian
patterns. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_of_moments
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable (uncurry f)) (hK : ∀ θ x, |f θ x| ≤ K)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ))) atTop
          (𝓝 0) :=
  tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le
    (ρ := fun N => ν.prod (Measure.pi fun _ : Fin N => μ)) (U := fun N => typedEnergy[N, f])
    (fun N σ => measurable_typedEnergy hf σ) (fun N σ y => hK _ _) hM (by
      simpa using (tendsto_integral_isingPatternFreeEnergy_sub_gaussian (ν := ν) h3 h1 h2 hf hK hc
        (hM.eventually_le_const (lt_add_one α))).add
          ((IsIntegrableActivation.of_abs_le (ν := ν)
            hf hK).tendsto_integral_isingPatternFreeEnergy hα hM))

/-- **The error of the variational value.** Let `f` and `g` satisfy the integrability conditions,
and let `φ ≥ 0` be integrable over the type and the field. If the free energies of one pattern
differ by at most the average of `φ`, for every law of the configurations, then the variational
values at `α` differ by at most `α 𝔼 φ`. This follows from the limit of the free energies. -/
theorem IsIntegrableActivation.abs_randomPerceptronParisiValue_sub_le
    (hf : IsIntegrableActivation ν f) (hg : IsIntegrableActivation ν g) (hφ0 : ∀ θ y, 0 ≤ φ θ y)
    (hφ : Integrable (uncurry φ) (ν.prod (gaussianReal 0 1)))
    (h : ∀ {N : ℕ} (θ : Θ) (u : (Fin N → ℤˣ) → ℝ) (P : Measure (Fin N → ℤˣ))
      [IsProbabilityMeasure P],
      |Real.log (∫ σ, Real.exp (g θ (u σ)) ∂P) - Real.log (∫ σ, Real.exp (f θ (u σ)) ∂P)| ≤
        ∫ σ, φ θ (u σ) ∂P) (hα : 0 ≤ α) :
    |randomPerceptronParisiValue ν g α - randomPerceptronParisiValue ν f α| ≤
      α * ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) :=
    ⟨fun N => ⌊α * N⌋₊,
      (tendsto_nat_floor_mul_div_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))⟩
  refine le_of_tendsto_of_tendsto ((hg.tendsto_integral_isingPatternFreeEnergy hα hM).sub
    (hf.tendsto_integral_isingPatternFreeEnergy hα hM)).abs (hM.mul_const _) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hmp (σ : Fin N → ℤˣ) := (MeasurePreserving.id ν).prod (measurePreserving_patternField hN σ)
  have hle := (integrable_and_integral_abs_isingPatternFreeEnergy_sub_le
    (measurable_typedEnergy hf.measurable) (measurable_typedEnergy hg.measurable)
    (φ := typedEnergy[N, φ]) (fun _ _ => hφ0 _ _)
    (fun σ => (hmp σ).integrable_comp_of_integrable hφ)
    (fun σ => ((hmp σ).integral_comp_of_aestronglyMeasurable hφ.1).le)
    (fun x P _ => h x.1 (fun σ => patternField[N, σ, x.2]) P) (M N)).2
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [← integral_sub (hg.integrable_isingPatternFreeEnergy hN _)
    (hf.integrable_isingPatternFreeEnergy hN _), div_mul_eq_mul_div,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hle) (by positivity)

/-! ### Activation functions of linear growth -/

section LinearGrowth

variable {k : Θ → ℝ} {L J K C : ℝ}

/-- The replacement: `0` for the types with `k θ > J`, and otherwise the truncation of `f θ` at the
levels `-K` and `2 K`. -/
private noncomputable def cutActivation (f : Θ → ℝ → ℝ) (k : Θ → ℝ) (J K : ℝ) (θ : Θ) (y : ℝ) :
    ℝ :=
  if k θ ≤ J then min (max (f θ y) (-K)) (2 * K / (2 - 1)) else 0

/-- The error function of the replacement. -/
private noncomputable def cutError (f : Θ → ℝ → ℝ) (k : Θ → ℝ) (L J K : ℝ) (θ : Θ) (y : ℝ) : ℝ :=
  if k θ ≤ J then 2 * Real.exp (-K) * Real.exp (2 * |f θ y|) else 2 * (k θ + Real.exp (L * |y|))

private theorem measurable_cutActivation (hf : Measurable (uncurry f)) (hk : Measurable k) :
    Measurable (uncurry (cutActivation f k J K)) :=
  Measurable.ite (measurableSet_le (hk.comp measurable_fst) measurable_const)
    ((hf.max measurable_const).min measurable_const) measurable_const

private theorem measurable_cutError (hf : Measurable (uncurry f)) (hk : Measurable k) :
    Measurable (uncurry (cutError f k L J K)) := by
  refine Measurable.ite (measurableSet_le (hk.comp measurable_fst) measurable_const) ?_
    (by fun_prop)
  exact ((continuous_abs.measurable.comp hf).const_mul 2).exp.const_mul _

omit [MeasurableSpace Θ] in
private theorem abs_cutActivation_le (θ : Θ) (y : ℝ) :
    |cutActivation f k J K θ y| ≤ max |K| |2 * K / (2 - 1)| := by
  by_cases h : k θ ≤ J
  · simpa only [cutActivation, h, ite_true] using abs_min_max_neg_le (f θ y) K (2 * K / (2 - 1))
  · simp only [cutActivation, h, ite_false, abs_zero]
    exact (abs_nonneg K).trans (le_max_left _ _)

omit [MeasurableSpace Θ] in
private theorem continuousAt_cutActivation {θ : Θ} {y : ℝ} (h : ContinuousAt (f θ) y) :
    ContinuousAt (cutActivation f k J K θ) y := by
  by_cases hθ : k θ ≤ J
  · have e : cutActivation f k J K θ = fun y => min (max (f θ y) (-K)) (2 * K / (2 - 1)) :=
      funext fun y => by simp only [cutActivation, hθ, ite_true]
    rw [e]
    exact (h.max continuousAt_const).min continuousAt_const
  · have e : cutActivation f k J K θ = fun _ => 0 :=
      funext fun y => by simp only [cutActivation, hθ, ite_false]
    rw [e]
    exact continuousAt_const

omit [MeasurableSpace Θ] in
private theorem cutError_nonneg (hk0 : ∀ θ, 0 ≤ k θ) (θ : Θ) (y : ℝ) :
    0 ≤ cutError f k L J K θ y := by
  have := hk0 θ
  by_cases h : k θ ≤ J <;> simp only [cutError, h, ite_true, ite_false] <;> positivity

omit [MeasurableSpace Θ] in
/-- The error for one pattern is at most the average of `cutError` over the configurations. -/
private theorem abs_log_integral_exp_cutActivation_sub_le (hK : 0 ≤ K)
    (hfk : ∀ θ y, |f θ y| ≤ k θ + L * |y|) {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : Θ) (u : S → ℝ) (P : Measure S) [IsProbabilityMeasure P] :
    |Real.log (∫ σ, Real.exp (cutActivation f k J K θ (u σ)) ∂P) -
      Real.log (∫ σ, Real.exp (f θ (u σ)) ∂P)| ≤ ∫ σ, cutError f k L J K θ (u σ) ∂P := by
  by_cases h : k θ ≤ J
  · simp only [cutActivation, cutError, h, ite_true]
    exact abs_log_integral_exp_truncation_sub_le (f := fun σ => f θ (u σ))
      Measurable.of_discrete.aemeasurable one_lt_two hK .of_finite
  · simp only [cutActivation, cutError, h, ite_false, Real.exp_zero, integral_const, probReal_univ,
      one_smul, Real.log_one, zero_sub, abs_neg]
    have hk0 : 0 ≤ k θ := by simpa using (abs_nonneg _).trans (hfk θ 0)
    refine (abs_log_integral_exp_le_integral_add_div P (fun σ => f θ (u σ))
      (Real.exp_pos (k θ))).trans (integral_mono .of_finite .of_finite fun σ => ?_)
    have h1 := hfk θ (u σ)
    have h2 : Real.exp (f θ (u σ)) / Real.exp (k θ) ≤ Real.exp (L * |u σ|) := by
      rw [← Real.exp_sub, Real.exp_le_exp]
      linarith only [h1, le_abs_self (f θ (u σ))]
    simp only [Real.log_exp, abs_of_nonneg hk0]
    linarith only [h1, h2, Real.add_one_le_exp (L * |u σ|)]

/-- The error function for a field `u` with `𝔼 exp (2 L |u|) ≤ C`. The bound depends only on `C` and
the law of the type. -/
private theorem integrable_and_integral_cutError_le (hf : Measurable (uncurry f))
    (hkm : Measurable k) (hk : Integrable k ν) (hL : 0 ≤ L) (hfk : ∀ θ y, |f θ y| ≤ k θ + L * |y|)
    {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ] {u : Y → ℝ}
    (hu : Measurable u) (hi : Integrable (fun y => Real.exp (2 * L * |u y|)) ρ)
    (hC : ∫ y, Real.exp (2 * L * |u y|) ∂ρ ≤ C) :
    Integrable (fun z : Θ × Y => cutError f k L J K z.1 (u z.2)) (ν.prod ρ) ∧
      ∫ z, cutError f k L J K z.1 (u z.2) ∂(ν.prod ρ) ≤
        2 * Real.exp (-K) * Real.exp (2 * J) * C +
          2 * ∫ θ, {θ | J < k θ}.indicator (fun θ => k θ + C) θ ∂ν := by
  have hk0 (θ : Θ) : 0 ≤ k θ := by simpa using (abs_nonneg _).trans (hfk θ 0)
  have hA : MeasurableSet {θ | J < k θ} := measurableSet_lt measurable_const hkm
  let c := 2 * Real.exp (-K) * Real.exp (2 * J)
  let E (y : Y) : ℝ := Real.exp (2 * L * |u y|)
  let Ψ (z : Θ × Y) : ℝ := c * E z.2 + 2 * ({θ | J < k θ}.indicator k z.1 +
    {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) z.1 * E z.2)
  have hle (z : Θ × Y) : cutError f k L J K z.1 (u z.2) ≤ Ψ z := by
    have h1 := hfk z.1 (u z.2)
    by_cases h : k z.1 ≤ J
    · have h2 : z.1 ∉ {θ | J < k θ} := not_lt.2 h
      simp only [cutError, h, ite_true, Ψ, Set.indicator_of_notMem h2, zero_mul, add_zero, mul_zero,
        c, E]
      rw [mul_assoc (2 * Real.exp (-K)), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      linarith only [h, h1]
    · have h2 : z.1 ∈ {θ | J < k θ} := not_le.1 h
      simp only [cutError, h, ite_false, Ψ, Set.indicator_of_mem h2, one_mul, E]
      have h3 : Real.exp (L * |u z.2|) ≤ Real.exp (2 * L * |u z.2|) :=
        Real.exp_le_exp.2 (by linarith only [mul_nonneg hL (abs_nonneg (u z.2))])
      have h4 : 0 ≤ c * Real.exp (2 * L * |u z.2|) := by positivity
      linarith only [h3, h4]
  have i1 : Integrable (fun z : Θ × Y => c * E z.2) (ν.prod ρ) := (hi.const_mul c).comp_snd ν
  have i2 : Integrable (fun z : Θ × Y => {θ | J < k θ}.indicator k z.1) (ν.prod ρ) :=
    (hk.indicator hA).comp_fst ρ
  have i3 : Integrable (fun z : Θ × Y => {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) z.1 * E z.2)
      (ν.prod ρ) := ((integrable_const (1 : ℝ)).indicator hA).mul_prod hi
  have hΨ : Integrable Ψ (ν.prod ρ) := i1.add ((i2.add i3).const_mul 2)
  have hφ : Integrable (fun z : Θ × Y => cutError f k L J K z.1 (u z.2)) (ν.prod ρ) :=
    hΨ.mono' ((measurable_cutError hf hkm).comp (by fun_prop :
      Measurable fun z : Θ × Y => (z.1, u z.2))).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (cutError_nonneg hk0 _ _)]
        exact hle z)
  refine ⟨hφ, (integral_mono hφ hΨ hle).trans ?_⟩
  have e : ∫ z, Ψ z ∂(ν.prod ρ) = c * ∫ y, E y ∂ρ + 2 * ((∫ θ, {θ | J < k θ}.indicator k θ ∂ν) +
      (∫ θ, {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) θ ∂ν) * ∫ y, E y ∂ρ) := by
    refine (integral_add i1 ((i2.add i3).const_mul 2)).trans ?_
    rw [integral_const_mul 2, integral_add' i2 i3, integral_prod_mul]
    simp only [integral_fun_snd (fun y => c * E y), integral_fun_fst, probReal_univ, one_smul,
      integral_const_mul]
  have e2 : ∫ θ, {θ | J < k θ}.indicator (fun θ => k θ + C) θ ∂ν =
      (∫ θ, {θ | J < k θ}.indicator k θ ∂ν) +
        (∫ θ, {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) θ ∂ν) * C := by
    rw [← integral_mul_const, ← integral_add (hk.indicator hA)
      (((integrable_const (1 : ℝ)).indicator hA).mul_const C)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases h : θ ∈ {θ | J < k θ} <;> simp [h]
  rw [e, e2]
  have h5 : 0 ≤ ∫ θ, {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) θ ∂ν :=
    integral_nonneg fun θ => Set.indicator_nonneg (fun _ _ => zero_le_one) θ
  gcongr

/-- For large `J` and `K` the mean of the error function is small. -/
private theorem exists_cut_levels (hkm : Measurable k) (hk : Integrable k ν) (C : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ J K : ℝ, 0 ≤ K ∧ 2 * Real.exp (-K) * Real.exp (2 * J) * C +
      2 * ∫ θ, {θ | J < k θ}.indicator (fun θ => k θ + C) θ ∂ν ≤ η := by
  obtain ⟨J, hJ⟩ := (((hk.add (integrable_const C)).tendsto_integral_indicator_lt_atTop
    fun r => measurableSet_lt measurable_const hkm).eventually_le_const
      (by positivity : 0 < η / 4)).exists
  have hlim : Tendsto (fun K : ℝ => 2 * Real.exp (-K) * Real.exp (2 * J) * C) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const
      (Real.exp (2 * J))).mul_const C
  obtain ⟨K, hK0, hK⟩ := ((eventually_ge_atTop 0).and
    (hlim.eventually_le_const (half_pos hη))).exists
  refine ⟨J, K, hK0, ?_⟩
  have hJ' : ∫ θ, {θ | J < k θ}.indicator (fun θ => k θ + C) θ ∂ν ≤ η / 4 := hJ
  linarith only [hK, hJ']

/-- The mean error of the replacement for `m` patterns, if `𝔼 exp (2 L |u|) ≤ C` for the field `u`
of every configuration. -/
private theorem integrable_and_integral_abs_cutActivation_sub_le (hf : Measurable (uncurry f))
    (hkm : Measurable k) (hk : Integrable k ν) (hL : 0 ≤ L) (hfk : ∀ θ y, |f θ y| ≤ k θ + L * |y|)
    (hK : 0 ≤ K) {N : ℕ} {ρ : Measure (Fin N → ℝ)} [IsProbabilityMeasure ρ]
    (hC : ∀ σ : Fin N → ℤˣ, Integrable (fun x => Real.exp (2 * L * |patternField[N, σ, x]|)) ρ ∧
      ∫ x, Real.exp (2 * L * |patternField[N, σ, x]|) ∂ρ ≤ C) {η : ℝ}
    (hη : 2 * Real.exp (-K) * Real.exp (2 * J) * C +
      2 * ∫ θ, {θ | J < k θ}.indicator (fun θ => k θ + C) θ ∂ν ≤ η) (m : ℕ) :
    Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, cutActivation f k J K] x)
        (Measure.pi fun _ : Fin m => ν.prod ρ) ∧
      Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, f] x)
        (Measure.pi fun _ : Fin m => ν.prod ρ) ∧
      ∫ x, |isingPatternFreeEnergy typedEnergy[N, cutActivation f k J K] x -
        isingPatternFreeEnergy typedEnergy[N, f] x| ∂(Measure.pi fun _ : Fin m => ν.prod ρ) ≤
          m * η := by
  have hk0 (θ : Θ) : 0 ≤ k θ := by simpa using (abs_nonneg _).trans (hfk θ 0)
  have hgm : Measurable (uncurry (cutActivation f k J K)) := measurable_cutActivation hf hkm
  have hb (σ : Fin N → ℤˣ) := integrable_and_integral_cutError_le (J := J) (K := K) hf hkm hk hL
    hfk (by fun_prop : Measurable fun x : Fin N → ℝ => patternField[N, σ, x]) (hC σ).1 (hC σ).2
  have hle (x : Θ × (Fin N → ℝ)) (P : Measure (Fin N → ℤˣ)) [IsProbabilityMeasure P] :=
    abs_log_integral_exp_cutActivation_sub_le (J := J) hK hfk x.1
      (fun σ => patternField[N, σ, x.2]) P
  obtain ⟨h3, h4⟩ := integrable_and_integral_abs_isingPatternFreeEnergy_sub_le (ρ := ν.prod ρ)
    (U := typedEnergy[N, f]) (U' := typedEnergy[N, cutActivation f k J K])
    (φ := typedEnergy[N, cutError f k L J K]) (measurable_typedEnergy hf)
    (measurable_typedEnergy hgm) (fun _ _ => cutError_nonneg hk0 _ _)
    (fun σ => (hb σ).1) (fun σ => (hb σ).2.trans hη) hle m
  have h5 := (memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le (ρ := ν.prod ρ)
    (U := typedEnergy[N, cutActivation f k J K]) (measurable_typedEnergy hgm)
    (fun _ _ => abs_cutActivation_le _ _) m).1.integrable one_le_two
  refine ⟨h5, (h5.sub h3).congr (.of_forall fun x => ?_), h4⟩
  simp only [Pi.sub_apply, sub_sub_cancel]

/-- The theorem for a measurable bound `k` and `0 ≤ L`. -/
private theorem tendsto_of_forall_abs_le {t : ℝ} (ht : 0 < t)
    (he : Integrable (fun x => Real.exp (t * |x|)) μ) (h1 : ∫ x, x ∂μ = 0)
    (h2 : ∫ x, x ^ 2 ∂μ = 1) (hf : Measurable (uncurry f)) (hkm : Measurable k)
    (hk : Integrable k ν) (hL : 0 ≤ L) (hfk : ∀ θ y, |f θ y| ≤ k θ + L * |y|)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    (∀ᶠ N : ℕ in atTop, Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, f] x)
      (Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ))) ∧
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ))) atTop
          (𝓝 0) := by
  have hk0 (θ : Θ) : 0 ≤ k θ := by simpa using (abs_nonneg _).trans (hfk θ 0)
  have hfI := IsIntegrableActivation.of_abs_le_add_mul_abs (ν := ν) hf hk (memLp_const L) hfk
  obtain ⟨C₁, hC₁⟩ := exists_eventually_forall_integral_exp_mul_abs_patternField_le ht he h1
    (t := 2 * L) (by positivity)
  have hG := integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (2 * L)
  set C := max C₁ (∫ y, Real.exp (2 * L * |y|) ∂gaussianReal 0 1)
  have hCN : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → ℤˣ,
      Integrable (fun x => Real.exp (2 * L * |patternField[N, σ, x]|))
        (Measure.pi fun _ : Fin N => μ) ∧ ∫ x, Real.exp (2 * L * |patternField[N, σ, x]|)
          ∂(Measure.pi fun _ : Fin N => μ) ≤ C :=
    hC₁.mono fun N h σ => (h σ).imp_right fun h => h.trans (le_max_left C₁ _)
  constructor
  · obtain ⟨J, K, hK, hJK⟩ := exists_cut_levels hkm hk C one_pos
    exact hCN.mono fun N h =>
      (integrable_and_integral_abs_cutActivation_sub_le hf hkm hk hL hfk hK h hJK (M N)).2.1
  refine tendsto_integral_norm_sub_of_forall_exists (E := ℝ)
    (P := fun N : ℕ => Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ))
    fun ε hε => ?_
  have hα1 : 0 < α + 1 := by positivity
  obtain ⟨J, K, hK, hJK⟩ := exists_cut_levels hkm hk C (by positivity : 0 < ε / (α + 1))
  have hgm : Measurable (uncurry (cutActivation f k J K)) := measurable_cutActivation hf hkm
  have hφ := integrable_and_integral_cutError_le (J := J) (K := K) hf hkm hk hL hfk
    measurable_id hG (le_max_right C₁ _)
  refine ⟨_, randomPerceptronParisiValue ν (cutActivation f k J K) α, ?_,
    tendsto_integral_abs_isingPatternFreeEnergy_sub_of_moments (integrable_abs_pow_three_of_exp ht
      he) h1 h2 hgm abs_cutActivation_le (hc.mono fun θ hθ => hθ.mono fun x hx =>
        continuousAt_cutActivation hx) hα hM, ?_⟩
  · refine (hfI.abs_randomPerceptronParisiValue_sub_le (.of_abs_le hgm abs_cutActivation_le)
      (cutError_nonneg hk0) hφ.1
      (fun θ u P _ => abs_log_integral_exp_cutActivation_sub_le hK hfk θ u P) hα).trans
        ((mul_le_mul_of_nonneg_left (hφ.2.trans hJK) hα).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ hα1, mul_comm]
    exact mul_le_mul_of_nonneg_left (lt_add_one α).le hε.le
  · filter_upwards [hM.eventually_le_const (lt_add_one α), hCN] with N hMN h
    have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 N.cast_nonneg
    obtain ⟨h3, h4, h5⟩ :=
      integrable_and_integral_abs_cutActivation_sub_le hf hkm hk hL hfk hK h hJK (M N)
    refine ⟨h3.const_mul _, (h4.const_mul _).sub (h3.const_mul _), ?_⟩
    simp only [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hN0, integral_const_mul,
      abs_sub_comm (isingPatternFreeEnergy typedEnergy[N, f] _)]
    calc _ ≤ (N : ℝ)⁻¹ * (M N * (ε / (α + 1))) := mul_le_mul_of_nonneg_left h5 hN0
      _ = M N / N * (ε / (α + 1)) := by ring
      _ ≤ (α + 1) * (ε / (α + 1)) := mul_le_mul_of_nonneg_right hMN (by positivity)
      _ = ε := mul_div_cancel₀ ε hα1.ne'

/-- **The Parisi formula for random activation functions of linear growth and patterns of a general
law.** The entries of the patterns are independent with the law `μ`, with mean `0`, variance `1` and
`𝔼 exp (t |x|) < ∞` for one `t > 0`. Every pattern has an independent type `θ` with the law `ν` and
the activation function `f θ`. The family `f` is jointly measurable, and for almost every `θ` the
function `f θ` is continuous at almost every point for the Gaussian law, and
`|f θ y| ≤ k θ + L |y|` for all `y`, where `k` is integrable. If `M N / N → α` with `α ≥ 0`, then
the free energy per spin converges, in `L¹` and in mean, to the variational value, which is the one
for Gaussian patterns. -/
theorem tendsto_isingPatternFreeEnergy_of_exp_moment {t : ℝ} (ht : 0 < t)
    (he : Integrable (fun x => Real.exp (t * |x|)) μ) (h1 : ∫ x, x ∂μ = 0)
    (h2 : ∫ x, x ^ 2 ∂μ = 1) (hf : Measurable (uncurry f)) (hk : Integrable k ν)
    (hfk : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ k θ + L * |y|)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ))) atTop
          (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ))) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  -- a measurable set of types of full measure on which the bound holds with a measurable `k₀`
  let k₀ := hk.aestronglyMeasurable.mk k
  have hk₀ : StronglyMeasurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk
  have hs : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ k₀ θ + |L| * |y| := by
    filter_upwards [hfk, hk.aestronglyMeasurable.ae_eq_mk] with θ h h' y
    exact (h y).trans (add_le_add h'.le (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg y)))
  obtain ⟨s', hs', hsm', hs0⟩ := exists_measurable_superset_of_null (ae_iff.1 hs)
  let s := s'ᶜ
  have hsm : MeasurableSet s := hsm'.compl
  have hs1 (θ : Θ) (h : θ ∈ s) : ∀ y, |f θ y| ≤ k₀ θ + |L| * |y| :=
    not_not.1 fun h' => h (hs' h')
  have hs2 : ∀ᵐ θ ∂ν, θ ∈ s := measure_eq_zero_iff_ae_notMem.1 hs0
  let g (θ : Θ) (y : ℝ) : ℝ := s.indicator (fun θ => f θ y) θ
  have hgm : Measurable (uncurry g) := hf.indicator (measurable_fst hsm)
  have hgf : ∀ᵐ θ ∂ν, g θ = f θ := hs2.mono fun θ h => funext fun y => by
    simp only [g, Set.indicator_of_mem h]
  obtain ⟨hint, hlim⟩ := tendsto_of_forall_abs_le (ν := ν) (f := g) (k := s.indicator k₀)
    ht he h1 h2 hgm (hk₀.measurable.indicator hsm)
    ((hk.congr hk.aestronglyMeasurable.ae_eq_mk).indicator hsm) (abs_nonneg L) (fun θ y => by
      by_cases h : θ ∈ s
      · simpa only [g, h, Set.indicator_of_mem] using hs1 θ h y
      · simp only [g, h, Set.indicator_of_notMem, not_false_iff, abs_zero, zero_add]
        positivity)
    (by filter_upwards [hc, hgf] with θ h h'; rwa [h']) hα hM
  have e : randomPerceptronParisiValue ν g α = randomPerceptronParisiValue ν f α := by
    simp only [randomPerceptronParisiValue_def]
    congr! 5
    exact integral_congr_ae (hgf.mono fun θ h => by simp only [h])
  rw [e] at hlim
  clear_value g
  have h (N : ℕ) : ∀ᵐ x ∂Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ),
      isingPatternFreeEnergy typedEnergy[N, g] x = isingPatternFreeEnergy typedEnergy[N, f] x := by
    have h : ∀ᵐ x ∂Measure.pi fun _ : Fin (M N) => ν.prod (Measure.pi fun _ : Fin N => μ), ∀ a,
        g (x a).1 = f (x a).1 := ae_all_iff.2 fun a => (Measure.quasiMeasurePreserving_fst.comp
          (Measure.quasiMeasurePreserving_eval _ a)).ae hgf
    exact h.mono fun x hx => by simp only [isingPatternFreeEnergy_def, hx]
  refine ⟨hlim.congr fun N => integral_congr_ae ((h N).mono fun x hx => by simp only [hx]), ?_⟩
  have hmean := tendsto_integral_of_tendsto_integral_norm_sub
    (hint.mono fun N hN => hN.const_mul (N : ℝ)⁻¹) hlim
  simp only [integral_const_mul] at hmean
  exact hmean.congr fun N => congrArg _ (integral_congr_ae (h N))

end LinearGrowth

end SpinGlasses
