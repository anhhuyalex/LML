/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MeasurableReplacement
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpTruncation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.TailSetIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# Random activation functions and patterns of a general law

Every pattern of the Ising perceptron has an independent random type `θ` with the law `ν` and the
activation function `f θ`. The entries of the patterns are independent with mean `0` and variance
`1`; their laws may depend on the site. The free energy per spin has the same limit as for Gaussian
entries, in two cases. In the first case `f` is bounded and the third moments are bounded. In the
second case `f θ y ≤ k θ + u y` and `|f θ y| ≤ k θ + w y` with an integrable `k`, and the means of
`exp (p u)` and `|w| ^ r` for the field of one pattern are bounded for one `p > 1` and one `r > 1`.
In both cases `f θ` has to be continuous at almost every point for the Gaussian law.

In the second case `f θ` is replaced by `0` for the types with a large `k θ`, and it is truncated
for the other types. The error for one pattern is an average over the configurations, so its mean
does not depend on the number of configurations. Entries with an exponential moment are treated in
`PatternLawExponentialMoment.lean`, and sub-Gaussian entries in `SubGaussianPatternLaw.lean`.

## Main results

* `SpinGlasses.tendsto_integral_abs_isingPatternFreeEnergy_sub_of_moments`: bounded activation
  functions.
* `SpinGlasses.tendsto_isingPatternFreeEnergy_of_integral_exp_le`: unbounded activation functions.
* `SpinGlasses.tendsto_perceptronFreeEnergy_of_const`: the case of one activation function.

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

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {f : Θ → ℝ → ℝ}
  {α K κ : ℝ} {M : ℕ → ℕ}

/-- **The Parisi formula for bounded random activation functions and patterns of a general law.**
The entries of the patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a
i` with mean `0`, variance `1` and third absolute moment at most `κ`. Every pattern has an
independent type `θ` with the law `ν` and the activation function `f θ`. The family `f` is bounded
and jointly measurable, and for almost every `θ` the function `f θ` is continuous at almost every
point for the Gaussian law. If `M N / N → α` with `α ≥ 0`, then the free energy per spin converges
in `L¹` to the variational value, which is the one for Gaussian patterns. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable (uncurry f)) (hK : ∀ θ x, |f θ x| ≤ K)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop
          (𝓝 0) :=
  tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le
    (ρ := fun N a => ν.prod (Measure.pi (μ N a))) (U := fun N => typedEnergy[N, f])
    (fun N σ => measurable_typedEnergy hf σ) (fun N σ y => hK _ _) hM (by
      simpa using (tendsto_integral_isingPatternFreeEnergy_sub_gaussian (ν := ν) h3 hκ h1 h2 hf hK
        hc (hM.eventually_le_const (lt_add_one α))).add
          ((IsIntegrableActivation.of_abs_le (ν := ν)
            hf hK).tendsto_integral_isingPatternFreeEnergy hM))

omit [∀ N a i, IsProbabilityMeasure (μ N a i)] in
/-- **One activation function as a constant family.** The free energy per spin of patterns with the
activation function `g` converges, in `L¹` and in mean, if this holds for patterns with random types
and the constant family `g`. -/
theorem tendsto_perceptronFreeEnergy_of_const [∀ N a i, SigmaFinite (μ N a i)] {g : ℝ → ℝ}
    (hg : Measurable g) (h :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
      isingPatternFreeEnergy typedEnergy[N, fun _ : Θ => g] x -
        randomPerceptronParisiValue ν (fun _ => g) α|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, fun _ : Θ => g] x
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν (fun _ => g) α))) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy g x - perceptronParisiValue g α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy g x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue g α)) := by
  rw [randomPerceptronParisiValue_const] at h
  exact ⟨h.1.congr fun N => integral_comp_isingPatternFreeEnergy_const_eq hg _
    (F := fun t => |(N : ℝ)⁻¹ * t - perceptronParisiValue g α|) (by fun_prop),
    h.2.congr fun N => congrArg _ (integral_isingPatternFreeEnergy_const_eq hg _)⟩

/-! ### Unbounded activation functions -/

section Envelope

variable {k : Θ → ℝ} {u w : ℝ → ℝ} {p r J K C : ℝ}

/-- The replacement: `0` for the types with `k θ > J`, and otherwise the truncation of `f θ` at the
levels `-K` and `2 K / (p - 1)`. -/
private noncomputable def cutActivation (f : Θ → ℝ → ℝ) (k : Θ → ℝ) (p J K : ℝ) (θ : Θ) (y : ℝ) :
    ℝ :=
  if k θ ≤ J then min (max (f θ y) (-K)) (2 * K / (p - 1)) else 0

/-- The error function of the replacement. -/
private noncomputable def cutError (f : Θ → ℝ → ℝ) (k : Θ → ℝ) (u w : ℝ → ℝ) (p J K : ℝ) (θ : Θ)
    (y : ℝ) : ℝ :=
  if k θ ≤ J then max (-K - f θ y) 0 + Real.exp (-K) * Real.exp (p * f θ y)
    else 2 * k θ + w y + Real.exp (u y)

private theorem measurable_cutActivation (hf : Measurable (uncurry f)) (hk : Measurable k) :
    Measurable (uncurry (cutActivation f k p J K)) :=
  Measurable.ite (measurableSet_le (hk.comp measurable_fst) measurable_const)
    ((hf.max measurable_const).min measurable_const) measurable_const

private theorem measurable_cutError (hf : Measurable (uncurry f)) (hk : Measurable k)
    (hu : Measurable u) (hw : Measurable w) : Measurable (uncurry (cutError f k u w p J K)) :=
  Measurable.ite (measurableSet_le (hk.comp measurable_fst) measurable_const)
    (((hf.const_sub _).max measurable_const).add ((hf.const_mul p).exp.const_mul _)) (by fun_prop)

omit [MeasurableSpace Θ] in
private theorem abs_cutActivation_le (θ : Θ) (y : ℝ) :
    |cutActivation f k p J K θ y| ≤ max |K| |2 * K / (p - 1)| := by
  by_cases h : k θ ≤ J
  · simpa only [cutActivation, h, ite_true] using abs_min_max_neg_le (f θ y) K (2 * K / (p - 1))
  · simp only [cutActivation, h, ite_false, abs_zero]
    exact (abs_nonneg K).trans (le_max_left _ _)

omit [MeasurableSpace Θ] in
private theorem continuousAt_cutActivation {θ : Θ} {y : ℝ} (h : ContinuousAt (f θ) y) :
    ContinuousAt (cutActivation f k p J K θ) y := by
  by_cases hθ : k θ ≤ J
  · have e : cutActivation f k p J K θ = fun y => min (max (f θ y) (-K)) (2 * K / (p - 1)) :=
      funext fun y => by simp only [cutActivation, hθ, ite_true]
    rw [e]
    exact (h.max continuousAt_const).min continuousAt_const
  · have e : cutActivation f k p J K θ = fun _ => 0 :=
      funext fun y => by simp only [cutActivation, hθ, ite_false]
    rw [e]
    exact continuousAt_const

omit [MeasurableSpace Θ] in
private theorem cutError_nonneg (hk0 : ∀ θ, 0 ≤ k θ) (hw0 : ∀ y, 0 ≤ w y) (θ : Θ) (y : ℝ) :
    0 ≤ cutError f k u w p J K θ y := by
  have := hk0 θ
  have := hw0 y
  by_cases h : k θ ≤ J <;> simp only [cutError, h, ite_true, ite_false] <;> positivity

omit [MeasurableSpace Θ] in
/-- The error for one pattern is at most the average of `cutError` over the configurations. -/
private theorem abs_log_integral_exp_cutActivation_sub_le (hp : 1 < p) (hK : 0 ≤ K)
    (hk0 : ∀ θ, 0 ≤ k θ) (hfu : ∀ θ y, f θ y ≤ k θ + u y) (hfw : ∀ θ y, |f θ y| ≤ k θ + w y)
    {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : Θ) (v : S → ℝ) (P : Measure S) [IsProbabilityMeasure P] :
    |Real.log (∫ σ, Real.exp (cutActivation f k p J K θ (v σ)) ∂P) -
      Real.log (∫ σ, Real.exp (f θ (v σ)) ∂P)| ≤ ∫ σ, cutError f k u w p J K θ (v σ) ∂P := by
  by_cases h : k θ ≤ J
  · simp only [cutActivation, cutError, h, ite_true]
    exact abs_log_integral_exp_truncation_sub_le (f := fun σ => f θ (v σ))
      Measurable.of_discrete.aemeasurable hp hK .of_finite .of_finite
  · simp only [cutActivation, cutError, h, ite_false, Real.exp_zero, integral_const, probReal_univ,
      one_smul, Real.log_one, zero_sub, abs_neg]
    refine (abs_log_integral_exp_le_integral_add_div P (fun σ => f θ (v σ))
      (Real.exp_pos (k θ))).trans (integral_mono .of_finite .of_finite fun σ => ?_)
    have h2 : Real.exp (f θ (v σ)) / Real.exp (k θ) ≤ Real.exp (u (v σ)) := by
      rw [← Real.exp_sub, Real.exp_le_exp]
      linarith only [hfu θ (v σ)]
    simp only [Real.log_exp, abs_of_nonneg (hk0 θ)]
    linarith only [hfw θ (v σ), h2]

omit [MeasurableSpace Θ] in
/-- The error function is at most a sum of products of a function of the type and a function of the
field. -/
private theorem cutError_le (hp : 1 < p) (hr : 1 ≤ r) (hJK : J < K) (hw0 : ∀ y, 0 ≤ w y)
    (hfu : ∀ θ y, f θ y ≤ k θ + u y) (hfw : ∀ θ y, |f θ y| ≤ k θ + w y) (θ : Θ) (y : ℝ) :
    cutError f k u w p J K θ y ≤
      ((K - J) ^ (1 - r) * w y ^ r + Real.exp (p * J - K) * Real.exp (p * u y)) +
        ({θ | J < k θ}.indicator (fun θ => 2 * k θ + 2) θ +
          {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) θ * (w y ^ r + Real.exp (p * u y))) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hKJ : 0 < K - J := sub_pos.2 hJK
  have hw := hw0 y
  by_cases h : k θ ≤ J
  · have h2 : θ ∉ {θ | J < k θ} := not_lt.2 h
    simp only [cutError, h, ite_true, Set.indicator_of_notMem h2, zero_mul, add_zero]
    refine add_le_add ?_ ?_
    · have h3 := max_neg_sub_le_rpow_mul (-w y) hKJ hr
      rw [abs_neg, abs_of_nonneg hw] at h3
      refine (max_le_max_right 0 ?_).trans h3
      linarith only [h, (abs_le.1 (hfw θ y)).1]
    · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (hfu θ y) hp0.le, mul_le_mul_of_nonneg_left h hp0.le]
  · have h2 : θ ∈ {θ | J < k θ} := not_le.1 h
    simp only [cutError, h, ite_false, Set.indicator_of_mem h2, one_mul]
    have h3 : w y ≤ 1 + w y ^ r := by
      rcases le_total (w y) 1 with h | h
      · linarith only [h, Real.rpow_nonneg hw r]
      · linarith only [Real.self_le_rpow_of_one_le h hr]
    have h4 : Real.exp (u y) ≤ 1 + Real.exp (p * u y) := by
      rcases le_total (u y) 0 with h | h
      · linarith only [Real.exp_le_one_iff.2 h, Real.exp_pos (p * u y)]
      · linarith only [Real.exp_le_exp.2 (le_mul_of_one_le_left h hp.le)]
    have h5 : 0 ≤ (K - J) ^ (1 - r) * w y ^ r + Real.exp (p * J - K) * Real.exp (p * u y) := by
      positivity
    linarith only [h3, h4, h5]

/-- The mean of the error function for a field `v`, if the means of `exp (p u(v))` and of
`w(v) ^ r` are at most `C`. The bound depends only on `C` and the law of the type. -/
private theorem integrable_and_integral_cutError_le (hf : Measurable (uncurry f))
    (hkm : Measurable k) (hk : Integrable k ν) (hk0 : ∀ θ, 0 ≤ k θ) (hum : Measurable u)
    (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (hp : 1 < p) (hr : 1 ≤ r) (hJK : J < K)
    (hfu : ∀ θ y, f θ y ≤ k θ + u y) (hfw : ∀ θ y, |f θ y| ≤ k θ + w y)
    {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ] {v : Y → ℝ}
    (hv : Measurable v)
    (hu : Integrable (fun y => Real.exp (p * u (v y))) ρ ∧ ∫ y, Real.exp (p * u (v y)) ∂ρ ≤ C)
    (hw : Integrable (fun y => w (v y) ^ r) ρ ∧ ∫ y, w (v y) ^ r ∂ρ ≤ C) :
    Integrable (fun z : Θ × Y => cutError f k u w p J K z.1 (v z.2)) (ν.prod ρ) ∧
      ∫ z, cutError f k u w p J K z.1 (v z.2) ∂(ν.prod ρ) ≤
        ((K - J) ^ (1 - r) + Real.exp (p * J - K)) * C +
          ∫ θ, {θ | J < k θ}.indicator (fun θ => 2 * k θ + 2 + 2 * C) θ ∂ν := by
  have hA : MeasurableSet {θ | J < k θ} := measurableSet_lt measurable_const hkm
  have hKJ : 0 < K - J := sub_pos.2 hJK
  have j1 : Integrable (fun θ => {θ | J < k θ}.indicator (fun θ => 2 * k θ + 2) θ) ν :=
    ((hk.const_mul 2).add (integrable_const 2)).indicator hA
  have j2 : Integrable (fun θ => {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) θ) ν :=
    (integrable_const (1 : ℝ)).indicator hA
  have i1 := (hw.1.const_mul ((K - J) ^ (1 - r))).add (hu.1.const_mul (Real.exp (p * J - K)))
  have i3 := j2.mul_prod (hw.1.add hu.1)
  have hΨ := (i1.comp_snd ν).add ((j1.comp_fst ρ).add i3)
  have hle (z : Θ × Y) := cutError_le hp hr hJK hw0 hfu hfw z.1 (v z.2)
  have hφ : Integrable (fun z : Θ × Y => cutError f k u w p J K z.1 (v z.2)) (ν.prod ρ) :=
    hΨ.mono' ((measurable_cutError hf hkm hum hwm).comp (by fun_prop :
      Measurable fun z : Θ × Y => (z.1, v z.2))).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (cutError_nonneg hk0 hw0 _ _)]
        exact hle z)
  refine ⟨hφ, (integral_mono hφ hΨ hle).trans ?_⟩
  simp only [integral_add' (i1.comp_snd ν) ((j1.comp_fst ρ).add i3), integral_prod_mul,
    integral_add' (j1.comp_fst ρ) i3, integral_fun_snd, integral_fun_fst, integral_add' hw.1 hu.1,
    integral_add' (hw.1.const_mul _) (hu.1.const_mul _), integral_const_mul]
  have e : ∫ θ, {θ | J < k θ}.indicator (fun θ => 2 * k θ + 2 + 2 * C) θ ∂ν =
      (∫ θ, {θ | J < k θ}.indicator (fun θ => 2 * k θ + 2) θ ∂ν) +
        (∫ θ, {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) θ ∂ν) * (C + C) := by
    rw [← integral_mul_const, ← integral_add j1 (j2.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases h : θ ∈ {θ | J < k θ} <;> simp [h, two_mul]
  simp only [probReal_univ, one_smul]
  rw [e, add_mul]
  have h5 : 0 ≤ ∫ θ, {θ | J < k θ}.indicator (fun _ => (1 : ℝ)) θ ∂ν :=
    integral_nonneg fun θ => Set.indicator_nonneg (fun _ _ => zero_le_one) θ
  gcongr
  exacts [hw.2, hu.2, hw.2, hu.2]

/-- For large `J` and `K` the mean of the error function is small. -/
private theorem exists_cut_levels (hkm : Measurable k) (hk : Integrable k ν) (p : ℝ) (hr : 1 < r)
    (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ J K : ℝ, 0 ≤ K ∧ J < K ∧
      ((K - J) ^ (1 - r) + Real.exp (p * J - K)) * C +
        ∫ θ, {θ | J < k θ}.indicator (fun θ => 2 * k θ + 2 + 2 * C) θ ∂ν ≤ η := by
  obtain ⟨J, hJ⟩ := ((((hk.const_mul 2).add (integrable_const 2)).add (integrable_const
    (2 * C))).tendsto_integral_indicator_lt_atTop fun r => measurableSet_lt measurable_const
      hkm).eventually_le_const (half_pos hη) |>.exists
  have hlim : Tendsto (fun K : ℝ => ((K - J) ^ (1 - r) + Real.exp (p * J - K)) * C) atTop
      (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (sub_pos.2 hr)).comp (tendsto_atTop_add_const_right _ (-J)
      tendsto_id)
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left atTop (p * J)
      tendsto_neg_atTop_atBot)
    simpa [sub_eq_add_neg, Function.comp_def] using (h1.add h2).mul_const C
  obtain ⟨K, ⟨hK0, hK1⟩, hK⟩ := (((eventually_ge_atTop 0).and (eventually_gt_atTop J)).and
    (hlim.eventually_le_const (half_pos hη))).exists
  exact ⟨J, K, hK0, hK1, (add_le_add hK hJ).trans_eq (add_halves η)⟩

/-- The mean error of the replacement for `m` patterns, if the means of `exp (p u)` and of `w ^ r`
for the field of every configuration are at most `C`. -/
private theorem integrable_and_integral_abs_cutActivation_sub_le (hf : Measurable (uncurry f))
    (hkm : Measurable k) (hk : Integrable k ν) (hk0 : ∀ θ, 0 ≤ k θ) (hum : Measurable u)
    (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (hp : 1 < p) (hr : 1 ≤ r) (hK : 0 ≤ K) (hJK : J < K)
    (hfu : ∀ θ y, f θ y ≤ k θ + u y) (hfw : ∀ θ y, |f θ y| ≤ k θ + w y)
    {N m : ℕ} {ρ : Fin m → Measure (Fin N → ℝ)} [∀ a, IsProbabilityMeasure (ρ a)]
    (hu : ∀ a (σ : Fin N → ℤˣ), Integrable (fun x => Real.exp (p * u patternField[N, σ, x])) (ρ a) ∧
      ∫ x, Real.exp (p * u patternField[N, σ, x]) ∂ρ a ≤ C)
    (hw : ∀ a (σ : Fin N → ℤˣ), Integrable (fun x => w patternField[N, σ, x] ^ r) (ρ a) ∧
      ∫ x, w patternField[N, σ, x] ^ r ∂ρ a ≤ C) {η : ℝ}
    (hη : ((K - J) ^ (1 - r) + Real.exp (p * J - K)) * C +
      ∫ θ, {θ | J < k θ}.indicator (fun θ => 2 * k θ + 2 + 2 * C) θ ∂ν ≤ η) :
    Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, cutActivation f k p J K] x)
        (Measure.pi fun a => ν.prod (ρ a)) ∧
      Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, f] x)
        (Measure.pi fun a => ν.prod (ρ a)) ∧
      ∫ x, |isingPatternFreeEnergy typedEnergy[N, cutActivation f k p J K] x -
        isingPatternFreeEnergy typedEnergy[N, f] x| ∂(Measure.pi fun a => ν.prod (ρ a)) ≤
          m * η := by
  have hgm : Measurable (uncurry (cutActivation f k p J K)) := measurable_cutActivation hf hkm
  have hb (a : Fin m) (σ : Fin N → ℤˣ) := integrable_and_integral_cutError_le hf hkm hk hk0 hum hwm
    hw0 hp hr hJK hfu hfw (by fun_prop : Measurable fun x : Fin N → ℝ => patternField[N, σ, x])
    (hu a σ) (hw a σ)
  have hle (x : Θ × (Fin N → ℝ)) (P : Measure (Fin N → ℤˣ)) [IsProbabilityMeasure P] :=
    abs_log_integral_exp_cutActivation_sub_le (J := J) hp hK hk0 hfu hfw x.1
      (fun σ => patternField[N, σ, x.2]) P
  obtain ⟨h3, h4⟩ := integrable_and_integral_abs_isingPatternFreeEnergy_sub_le
    (ρ := fun a => ν.prod (ρ a)) (U := typedEnergy[N, f])
    (U' := typedEnergy[N, cutActivation f k p J K])
    (φ := typedEnergy[N, cutError f k u w p J K]) (measurable_typedEnergy hf)
    (measurable_typedEnergy hgm) (fun _ _ => cutError_nonneg hk0 hw0 _ _)
    (fun a σ => (hb a σ).1) (fun a σ => (hb a σ).2.trans hη) hle
  have h5 := (memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le
    (fun a => ν.prod (ρ a))
    (U := typedEnergy[N, cutActivation f k p J K]) (measurable_typedEnergy hgm)
    fun _ _ => abs_cutActivation_le _ _).1.integrable one_le_two
  refine ⟨h5, (h5.sub h3).congr (.of_forall fun x => ?_), h4⟩
  simp only [Pi.sub_apply, sub_sub_cancel]

/-- The integrability conditions follow from the bounds for the Gaussian law. -/
private theorem isIntegrableActivation_of_envelope (hf : Measurable (uncurry f))
    (hk : Integrable k ν) (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (hp : 1 < p) (hr : 1 ≤ r) (hfu : ∀ θ y, f θ y ≤ k θ + u y) (hfw : ∀ θ y, |f θ y| ≤ k θ + w y)
    (hu : Integrable (fun y => Real.exp (p * u y)) (gaussianReal 0 1))
    (hw : Integrable (fun y => w y ^ r) (gaussianReal 0 1)) : IsIntegrableActivation ν f := by
  have hwi : Integrable w (gaussianReal 0 1) :=
    ((integrable_const 1).add hw).mono' hwm.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Pi.add_apply, Real.norm_of_nonneg (hw0 y)]
      rcases le_total (w y) 1 with h | h
      · linarith [Real.rpow_nonneg (hw0 y) r]
      · linarith [Real.self_le_rpow_of_one_le h hr])
  have hui : Integrable (fun y => Real.exp (u y)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_of_nonneg_of_le (t := 1) (X := u) hu zero_le_one hp.le
  have he (θ : Θ) : Integrable (fun y => Real.exp (f θ y)) (gaussianReal 0 1) :=
    (hui.const_mul (Real.exp (k θ))).mono' hf.of_uncurry_left.exp.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        exact Real.exp_le_exp.2 (hfu θ y))
  refine .of_log_integral_exp_le hf (((hk.comp_fst _).add (hwi.comp_snd ν)).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun z => hfw z.1 z.2)) (ae_of_all _ he)
    (hk.add (integrable_const (Real.log (∫ y, Real.exp (u y) ∂gaussianReal 0 1))))
    (ae_of_all _ fun θ => ?_)
  have h1 : ∫ y, Real.exp (f θ y) ∂gaussianReal 0 1 ≤
      Real.exp (k θ) * ∫ y, Real.exp (u y) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_mono (he θ) (hui.const_mul _) fun y => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hfu θ y)
  refine (Real.log_le_log (integral_exp_pos (he θ)) h1).trans_eq ?_
  rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hui).ne', Real.log_exp, Pi.add_apply]

/-- The theorem for a measurable `k ≥ 0`, for `w ≥ 0`, and for bounds that hold for all types. -/
private theorem tendsto_of_envelope (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable (uncurry f)) (hkm : Measurable k) (hk : Integrable k ν) (hk0 : ∀ θ, 0 ≤ k θ)
    (hum : Measurable u) (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (huc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt u x)
    (hwc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt w x) (hp : 1 < p) (hr : 1 < r)
    (hfu : ∀ θ y, f θ y ≤ k θ + u y) (hfw : ∀ θ y, |f θ y| ≤ k θ + w y)
    (hu : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (p * u patternField[N, σ, x])) (Measure.pi (μ N a)) ∧
        ∫ x, Real.exp (p * u patternField[N, σ, x]) ∂(Measure.pi (μ N a)) ≤ C)
    (hw : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => w patternField[N, σ, x] ^ r) (Measure.pi (μ N a)) ∧
        ∫ x, w patternField[N, σ, x] ^ r ∂(Measure.pi (μ N a)) ≤ C)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    (∀ᶠ N : ℕ in atTop, Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, f] x)
      (Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) ∧
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  -- the same bounds for the Gaussian law
  have hGu := integrable_and_integral_le_of_frequently_integral_comp_patternField_le h3 hκ
    h1 h2 (f := fun y => Real.exp (p * u y)) (by fun_prop)
    (huc.mono fun x hx => (hx.const_mul p).rexp) (fun _ => (Real.exp_pos _).le)
    (hu.mono fun N h => ⟨0, 1, h 0 1⟩).frequently
  have hGw := integrable_and_integral_le_of_frequently_integral_comp_patternField_le h3 hκ
    h1 h2 (f := fun y => w y ^ r) (by fun_prop)
    (hwc.mono fun x hx => hx.rpow_const (.inr (one_pos.trans hr).le))
    (fun y => Real.rpow_nonneg (hw0 y) r) (hw.mono fun N h => ⟨0, 1, h 0 1⟩).frequently
  have hcut {J K η : ℝ} (hK : 0 ≤ K) (hJK : J < K) (hη : ((K - J) ^ (1 - r) +
      Real.exp (p * J - K)) * C +
        ∫ θ, {θ | J < k θ}.indicator (fun θ => 2 * k θ + 2 + 2 * C) θ ∂ν ≤ η) :
      ∀ᶠ N : ℕ in atTop, _ := (hu.and hw).mono fun N h =>
    integrable_and_integral_abs_cutActivation_sub_le hf hkm hk hk0 hum hwm hw0 hp hr.le hK hJK
      hfu hfw (m := M N) (ρ := fun a => Measure.pi (μ N a)) (fun a => h.1 a) (fun a => h.2 a) hη
  constructor
  · obtain ⟨J, K, hK, hJK, h⟩ := exists_cut_levels hkm hk p hr C one_pos
    exact (hcut hK hJK h).mono fun N h => h.2.1
  refine tendsto_integral_abs_isingPatternFreeEnergy_sub_of_forall_exists
    (ρ := fun N a => ν.prod (Measure.pi (μ N a))) (U := fun N => typedEnergy[N, f]) hM
      fun δ hδ => ?_
  obtain ⟨J, K, hK, hJK, h⟩ := exists_cut_levels hkm hk p hr C hδ
  have hgm : Measurable (uncurry (cutActivation f k p J K)) := measurable_cutActivation hf hkm
  have hφ := integrable_and_integral_cutError_le hf hkm hk hk0 hum hwm hw0 hp hr.le hJK hfu hfw
    measurable_id hGu hGw
  refine ⟨fun N => typedEnergy[N, cutActivation f k p J K],
    randomPerceptronParisiValue ν (cutActivation f k p J K) α, ?_,
    tendsto_integral_abs_isingPatternFreeEnergy_sub_of_moments h3 hκ h1 h2 hgm
      abs_cutActivation_le (hc.mono fun θ hθ => hθ.mono fun x hx =>
        continuousAt_cutActivation hx) hM, (hcut hK hJK h).mono fun N h => ⟨h.1, h.1.sub h.2.1,
          h.2.2⟩⟩
  exact ((isIntegrableActivation_of_envelope hf hk hwm hw0 hp hr.le hfu hfw hGu.1
    hGw.1).abs_randomPerceptronParisiValue_sub_le (.of_abs_le hgm abs_cutActivation_le)
      (cutError_nonneg hk0 hw0) hφ.1 (fun θ v P _ =>
        abs_log_integral_exp_cutActivation_sub_le hp hK hk0 hfu hfw θ v P) hα).trans
          (mul_le_mul_of_nonneg_left (hφ.2.trans h) hα)

/-- **The Parisi formula for unbounded random activation functions and patterns of a general law.**
The entries of the patterns are independent, and the entry `i` of the pattern `a` has the law
`μ N a i` with mean `0`, variance `1` and third absolute moment at most `κ`. Every pattern has an
independent type `θ` with the law `ν` and the activation function `f θ`. The family `f` is jointly
measurable, and for almost every `θ` the function `f θ` is continuous at almost every point for the
Gaussian law, and `f θ y ≤ k θ + u y` and `|f θ y| ≤ k θ + w y` for all `y`. Here `k` is integrable,
and no exponential moment of `k` is needed. The functions `u` and `w` are measurable, and continuous
at almost every point. For one `p > 1`, one `r > 1` and all large `N`, the means of `exp (p u)` and
of `|w| ^ r` for the field of one pattern are at most `C`, for every configuration. If
`M N / N → α`, then the free energy per spin converges, in `L¹` and in mean, to the variational
value, which is the one for Gaussian patterns. -/
theorem tendsto_isingPatternFreeEnergy_of_integral_exp_le
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable (uncurry f)) (hk : Integrable k ν) (hum : Measurable u) (hwm : Measurable w)
    (huc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt u x)
    (hwc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt w x) (hp : 1 < p) (hr : 1 < r)
    (hfu : ∀ᵐ θ ∂ν, ∀ y, f θ y ≤ k θ + u y) (hfw : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ k θ + w y)
    (hu : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (p * u patternField[N, σ, x])) (Measure.pi (μ N a)) ∧
        ∫ x, Real.exp (p * u patternField[N, σ, x]) ∂(Measure.pi (μ N a)) ≤ C)
    (hw : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => |w patternField[N, σ, x]| ^ r) (Measure.pi (μ N a)) ∧
        ∫ x, |w patternField[N, σ, x]| ^ r ∂(Measure.pi (μ N a)) ≤ C)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  -- types without the bounds are replaced, and `k` is replaced by a measurable function `k₀`
  let k₀ := hk.aestronglyMeasurable.mk k
  have hk₀ : Measurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  obtain ⟨τ, hτm, hτs, hτ⟩ := exists_measurable_forall_and_ae_eq_id
    ((hfu.and hfw).and hk.aestronglyMeasurable.ae_eq_mk)
  have hgf : ∀ᵐ θ ∂ν, f (τ θ) = f θ := hτ.mono fun θ h => by rw [h]
  obtain ⟨hint, hlim⟩ := tendsto_of_envelope (ν := ν) (f := fun θ => f (τ θ))
    (k := fun θ => |k₀ (τ θ)|) (w := fun y => |w y|) h3 hκ h1 h2
    (hf.comp (hτm.prodMap measurable_id)) (by fun_prop)
    ((hk.abs.congr (by
      filter_upwards [hτ, hk.aestronglyMeasurable.ae_eq_mk] with θ h h'
      rw [h, h']))) (fun _ => abs_nonneg _) hum (by fun_prop) (fun _ => abs_nonneg _) huc
    (hwc.mono fun _ h => h.abs) hp hr
    (fun θ y => (((hτs θ).1.1 y).trans_eq (by rw [(hτs θ).2])).trans
      (add_le_add_left (le_abs_self _) _))
    (fun θ y => (((hτs θ).1.2 y).trans_eq (by rw [(hτs θ).2])).trans
      (add_le_add (le_abs_self _) (le_abs_self _))) hu hw
    (by filter_upwards [hc, hgf] with θ h h'; rwa [h']) hM
  have e : randomPerceptronParisiValue ν (fun θ => f (τ θ)) α =
      randomPerceptronParisiValue ν f α := by
    simp only [randomPerceptronParisiValue_def]
    congr! 5
    exact integral_congr_ae (hgf.mono fun θ h => by simp only [h])
  rw [e] at hlim
  have h (N : ℕ) : ∀ᵐ x ∂Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)),
      isingPatternFreeEnergy typedEnergy[N, fun θ => f (τ θ)] x =
        isingPatternFreeEnergy typedEnergy[N, f] x := by
    have h : ∀ᵐ x ∂Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)), ∀ a,
        f (τ (x a).1) = f (x a).1 := ae_all_iff.2 fun a => (Measure.quasiMeasurePreserving_fst.comp
          (Measure.quasiMeasurePreserving_eval _ a)).ae hgf
    exact h.mono fun x hx => by simp only [isingPatternFreeEnergy_def, hx]
  refine ⟨hlim.congr fun N => integral_congr_ae ((h N).mono fun x hx => by simp only [hx]), ?_⟩
  have hmean := tendsto_integral_of_tendsto_integral_norm_sub
    (hint.mono fun N hN => hN.const_mul (N : ℝ)⁻¹) hlim
  simp only [integral_const_mul] at hmean
  exact hmean.congr fun N => congrArg _ (integral_congr_ae (h N))

end Envelope

end SpinGlasses
