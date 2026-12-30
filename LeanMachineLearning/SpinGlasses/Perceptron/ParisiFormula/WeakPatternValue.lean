/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalPerturbation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# The variational value for a positive fraction of weak patterns

Consider the variational value `𝒫(f)` for random activation functions `f θ`, where the type `θ` has
any law `ν` and `f` satisfies the integrability conditions `IsIntegrableActivation`. A type `θ` is
*weak* if `f θ = 0`. Its activation function is replaced by `ε u θ`, where `u θ` is bounded. The
other types do not change. By the expansion of the pattern recursion,

`𝒫(f + ε u) = 𝒫(f) + ε α 𝔼 u θ (G) + ε² α / 2 (𝔼 u θ (G)² - m) + o(ε²)`,

where `m` is the largest value of `𝔼 ∫ K θ (p(s)) ds` among the minimizers `p` for `f`. Here `K θ r`
is the mean of `u θ X u θ Y` for two standard Gaussian variables with the covariance `r`.

## Main results

* `SpinGlasses.exists_isMinimizer_tendsto_randomPerceptronParisiValue_sub_div`: the expansion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {Θ : Type*} {f u K : Θ → ℝ → ℝ} {B : ℝ}

/-- The expansion of the recursion for one type, which is either weak or not perturbed. -/
theorem abs_monotonePathRecursion_add_const_mul_sub_le {f u K : ℝ → ℝ} (hfu : f = 0 ∨ u = 0)
    (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (ε : ℝ) :
    |monotonePathRecursion (fun x => f x + ε * u x) 1 p - (monotonePathRecursion f 1 p +
      ε * (∫ y, u y ∂gaussianReal 0 1) + ε ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
        ∫ s in (0 : ℝ)..1, K (p s)))| ≤ B ^ 3 / 3 * |ε| ^ 3 := by
  have h0 := monotonePathRecursion_zero hp
  rcases hfu with rfl | rfl
  · simpa [h0, Pi.zero_def] using abs_monotonePathRecursion_const_mul_sub_le hu hB hK hp ε
  · have h := abs_monotonePathRecursion_const_mul_sub_le (B := 0) hu (by simp) hK hp 1
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hI : ∫ s in (0 : ℝ)..1, K (p s) = 0 := abs_nonpos_iff.1 (by
      simp [h0] at h
      linarith)
    simp only [Pi.zero_apply, mul_zero, add_zero, integral_zero, hI]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
      mul_zero, add_zero, sub_self, abs_zero]
    positivity

variable [MeasurableSpace Θ]

omit [MeasurableSpace Θ] in
/-- The mean of the overlap function along a path is at most `B²`. -/
theorem abs_integral_overlapFunction_le {u K : ℝ → ℝ} (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) : |∫ s in (0 : ℝ)..1, K (p s)| ≤ B ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B ^ 2)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)).trans_eq (by simp)
  exact abs_overlapFunction_le hB hK (Icc_subset_Icc_left (by norm_num) (hp.mem_Icc s hs))

/-- The mean of the overlap function along a path is a measurable function of the type. -/
theorem measurable_integral_overlapFunction (hu : Measurable (Function.uncurry u))
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) : Measurable fun θ => ∫ s in (0 : ℝ)..1, K θ (p s) := by
  -- a measurable path with values in `[0, 1]` that is equal to `p` almost everywhere on `(0, 1)`
  obtain ⟨p', hp', hr, hae⟩ := hp.aemeasurable.exists_ae_eq_range_subset
    ((ae_restrict_mem measurableSet_Ioo).mono hp.mem_Icc) (nonempty_Icc.2 zero_le_one)
  have e (θ : Θ) : ∫ s in (0 : ℝ)..1, K θ (p s) = ∫ s in Ioo (0 : ℝ) 1, K θ (p' s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun s hs => congrArg (K θ) hs)
  simp only [e]
  exact (measurable_overlapFunction hu hK measurable_fst (hp'.comp measurable_snd) fun z =>
    Icc_subset_Icc_left (by norm_num) (hr (mem_range_self
      z.2))).stronglyMeasurable.integral_prod_right'.measurable

variable {ν : Measure Θ} [IsFiniteMeasure ν]

/-- The mean of the overlap function along a path is an integrable function of the type. -/
theorem integrable_integral_overlapFunction (hu : Measurable (Function.uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    Integrable (fun θ => ∫ s in (0 : ℝ)..1, K θ (p s)) ν :=
  .of_bound (measurable_integral_overlapFunction hu hK hp).aestronglyMeasurable (B ^ 2)
    (ae_of_all _ fun θ => abs_integral_overlapFunction_le (hB θ) (hK θ) hp)

/-- The mean along a path of an overlap function minus a constant. -/
theorem integral_overlapFunction_sub_const {u K : ℝ → ℝ} (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r) {p : ℝ → ℝ} (hp : IsMonotonePath 1 p)
    (c : ℝ) : ∫ r in (0 : ℝ)..1, (K (p r) - c) = (∫ r in (0 : ℝ)..1, K (p r)) - c := by
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable_comp ((continuousOn_overlapFunction hu hB
    hK).mono (Icc_subset_Icc_left (by norm_num)))) intervalIntegrable_const]
  simp

/-- The mean over the types and along a path of the overlap functions minus constants `c θ`. -/
theorem integral_integral_overlapFunction_sub_const (hu : Measurable (Function.uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) {c : Θ → ℝ} (hc : Integrable c ν) :
    ∫ θ, (∫ r in (0 : ℝ)..1, (K θ (p r) - c θ)) ∂ν =
      ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν - ∫ θ, c θ ∂ν := by
  simp only [integral_overlapFunction_sub_const hu.of_uncurry_left (hB _) (hK _) hp]
  exact integral_sub (integrable_integral_overlapFunction hu hB hK hp) hc

omit [IsFiniteMeasure ν] in
/-- A weighted mean over the types of a continuous function `g` of the means `∫ K θ (p(s)) ds` is
continuous along monotone paths. -/
theorem isPathContinuous_integral_mul_comp_integral_overlapFunction
    (hu : Measurable (Function.uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {w : Θ → ℝ} (hw : Integrable w ν)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IsPathContinuous 1 fun p => ∫ θ, w θ * g (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν := by
  intro q p hq hp hlim
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B ^ 2) (b := B ^ 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun θ => ‖w θ‖ * C) (fun n =>
    hw.aestronglyMeasurable.mul (hg.comp_aestronglyMeasurable
      (measurable_integral_overlapFunction hu hK (hq n)).aestronglyMeasurable))
    (hw.norm.mul_const C) (fun n => ae_of_all _ fun θ => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC _ (abs_le.1
        (abs_integral_overlapFunction_le (hB θ) (hK θ) (hq n)))) (norm_nonneg _)))
    (ae_of_all _ fun θ => ((hg.tendsto _).comp
      (isPathContinuous_integral_comp ((continuousOn_overlapFunction hu.of_uncurry_left (hB θ)
        (hK θ)).mono (Icc_subset_Icc_left (by norm_num))) hq hp hlim)).const_mul _)

/-- The mean of a power of the function `u θ` is an integrable function of the type. -/
theorem integrable_integral_pow (hu : Measurable (Function.uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (n : ℕ) : Integrable (fun θ => ∫ y, u θ y ^ n ∂gaussianReal 0 1) ν :=
  .of_bound (hu.pow_const n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (B ^ n)
    (ae_of_all _ fun θ => (norm_integral_le_of_ae_norm_le (ae_of_all _ fun y => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB θ y) n)))

/-- The expansion of the mean of the recursion over the types. -/
theorem abs_integral_monotonePathRecursion_add_const_mul_sub_le (hf : IsIntegrableActivation ν f)
    (hfu : ∀ θ, f θ = 0 ∨ u θ = 0) (hu : Measurable (Function.uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (ε : ℝ) :
    |∫ θ, monotonePathRecursion (fun x => f θ x + ε * u θ x) 1 p ∂ν -
      (∫ θ, monotonePathRecursion (f θ) 1 p ∂ν + ε * (∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν) +
        ε ^ 2 / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
          ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν))| ≤ B ^ 3 / 3 * |ε| ^ 3 * ν.real univ := by
  have h1 : Integrable (fun θ => ε * ∫ y, u θ y ∂gaussianReal 0 1) ν := by
    simpa only [pow_one] using (integrable_integral_pow hu hB 1).const_mul ε
  have h2 := integrable_integral_pow (ν := ν) hu hB 2
  have h3 := integrable_integral_overlapFunction (ν := ν) hu hB hK hp
  have h4 := hf.integrable_monotonePathRecursion hp
  have h5 : Integrable (fun θ => monotonePathRecursion (f θ) 1 p +
    ε * ∫ y, u θ y ∂gaussianReal 0 1) ν := h4.add h1
  have h6 : Integrable (fun θ => ε ^ 2 / 2 * ((∫ y, u θ y ^ 2 ∂gaussianReal 0 1) -
    ∫ s in (0 : ℝ)..1, K θ (p s))) ν := (h2.sub h3).const_mul _
  have h7 : Integrable (fun θ => monotonePathRecursion (f θ) 1 p +
      ε * (∫ y, u θ y ∂gaussianReal 0 1) + ε ^ 2 / 2 * ((∫ y, u θ y ^ 2 ∂gaussianReal 0 1) -
        ∫ s in (0 : ℝ)..1, K θ (p s))) ν := h5.add h6
  rw [← integral_sub h2 h3, ← integral_const_mul ε, ← integral_const_mul (ε ^ 2 / 2)]
  rw [← integral_add h4 h1, ← integral_add h5 h6]
  rw [← integral_sub ((hf.add_const_mul hu hB ε).integrable_monotonePathRecursion hp) h7,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all ν fun θ =>
    abs_monotonePathRecursion_add_const_mul_sub_le (hfu θ) hu.of_uncurry_left (hB θ) (hK θ) hp ε)

/-- **The second-order expansion of the variational value for weak patterns.** Among the minimizers
for `f` there is a minimizer `p` with the largest value of `𝔼 ∫ K θ (p(s)) ds`, and this value
determines the term of order `ε²` of the variational value for `f + ε u`. -/
theorem exists_isMinimizer_tendsto_randomPerceptronParisiValue_sub_div [IsProbabilityMeasure ν]
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (Function.uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {α : ℝ} (hα : 0 < α) :
    ∃ p, IsMonotonePath 1 p ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α ∧
      (∀ p', IsMonotonePath 1 p' →
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p' ∂ν : ℝ) : EReal) + isingEntropy p' =
          randomPerceptronParisiValue ν f α →
        ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p' s)) ∂ν ≤ ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν) ∧
      Tendsto (fun ε => (randomPerceptronParisiValue ν (fun θ x => f θ x + ε * u θ x) α -
          randomPerceptronParisiValue ν f α - ε * (α * ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν)) /
            ε ^ 2) (𝓝[≠] 0)
        (𝓝 (α / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
          ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν))) := by
  have hκ : IsPathContinuous 1 fun p => α / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
      ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν) := by
    intro q p hq hp hlim
    have h := isPathContinuous_integral_mul_comp_integral_overlapFunction hu hB hK
      (integrable_const (μ := ν) 1) continuous_id hq hp hlim
    simpa only [one_mul, id] using (h.const_sub _).const_mul (α / 2)
  have hr : Tendsto (fun ε : ℝ => α * (B ^ 3 / 3 * |ε| ^ 3) / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul (α * (B ^ 3 / 3)))).congr' ?_
    refine eventually_mem_nhdsWithin.mono fun ε hε => ?_
    have h1 : |ε| ≠ 0 := abs_ne_zero.2 hε
    dsimp only
    rw [← sq_abs ε]
    field_simp
  have hs : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
  obtain ⟨p, hp, hpP, hmin, hlim⟩ :=
    (hf.isPathContinuous_integral_monotonePathRecursion.const_mul
      α).exists_isMinimizer_tendsto_sub_div hκ
      (hf.coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath hα.le).symm
      (fun ε => ((hf.add_const_mul hu hB ε).coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath
        hα.le).symm)
      (c := fun ε => ε * (α * ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν))
      (eventually_mem_nhdsWithin.mono fun ε hε => sq_pos_of_ne_zero hε) hs hr
      (.of_forall fun ε q hq => by
        have h := mul_le_mul_of_nonneg_left (abs_integral_monotonePathRecursion_add_const_mul_sub_le
          hf hfu hu hB hK hq ε) hα.le
        rw [probReal_univ, mul_one] at h
        rw [← abs_of_pos hα, ← abs_mul, abs_of_pos hα] at h
        refine (congrArg abs ?_).trans_le h
        ring)
  refine ⟨p, hp, hpP, fun p' hp' h' => ?_, hlim⟩
  have h1 := (mul_le_mul_iff_of_pos_left (by positivity)).1 (hmin p' hp' h')
  linarith

end SpinGlasses
