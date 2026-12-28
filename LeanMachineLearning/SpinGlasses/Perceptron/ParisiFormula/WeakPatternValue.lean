/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalPerturbation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion

/-!
# The variational value for a positive fraction of weak patterns

Consider the variational value `𝒫(f)` for finitely many random activation functions `f θ` of linear
growth. A type `θ` is *weak* if `f θ = 0`. Its activation function is replaced by `ε u θ`, where
`u θ` is bounded. The other types do not change. By the expansion of the pattern recursion,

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
    (hu : Measurable u) (hB : ∀ x, |u x| ≤ B) (hKc : Continuous K)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (ε : ℝ) :
    |monotonePathRecursion (fun x => f x + ε * u x) 1 p - (monotonePathRecursion f 1 p +
      ε * (∫ y, u y ∂gaussianReal 0 1) + ε ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
        ∫ s in (0 : ℝ)..1, K (p s)))| ≤ B ^ 3 / 3 * |ε| ^ 3 := by
  have h0 := monotonePathRecursion_zero hp
  rcases hfu with rfl | rfl
  · simpa [h0, Pi.zero_def] using abs_monotonePathRecursion_const_mul_sub_le hu hB hKc hK hp ε
  · have h := abs_monotonePathRecursion_const_mul_sub_le (B := 0) hu (by simp) hKc hK hp 1
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hI : ∫ s in (0 : ℝ)..1, K (p s) = 0 := abs_nonpos_iff.1 (by
      simp [h0] at h
      linarith)
    simp only [Pi.zero_apply, mul_zero, add_zero, integral_zero, hI]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
      mul_zero, add_zero, sub_self, abs_zero]
    positivity

variable [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν]

/-- The expansion of the mean of the recursion over the types. -/
theorem abs_integral_monotonePathRecursion_add_const_mul_sub_le (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hKc : ∀ θ, Continuous (K θ))
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (ε : ℝ) :
    |∫ θ, monotonePathRecursion (fun x => f θ x + ε * u θ x) 1 p ∂ν -
      (∫ θ, monotonePathRecursion (f θ) 1 p ∂ν + ε * (∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν) +
        ε ^ 2 / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
          ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν))| ≤ B ^ 3 / 3 * |ε| ^ 3 := by
  rw [← integral_sub .of_finite .of_finite, ← integral_const_mul, ← integral_const_mul]
  rw [← integral_add .of_finite .of_finite, ← integral_add .of_finite .of_finite,
    ← integral_sub .of_finite .of_finite, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all ν fun θ =>
    abs_monotonePathRecursion_add_const_mul_sub_le (hfu θ) (hu θ) (hB θ) (hKc θ) (hK θ) hp
      ε)).trans_eq (by rw [probReal_univ, mul_one])

/-- **The second-order expansion of the variational value for weak patterns.** Among the minimizers
for `f` there is a minimizer `p` with the largest value of `𝔼 ∫ K θ (p(s)) ds`, and this value
determines the term of order `ε²` of the variational value for `f + ε u`. -/
theorem exists_isMinimizer_tendsto_randomPerceptronParisiValue_sub_div
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hKc : ∀ θ, Continuous (K θ))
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
  have := Fintype.ofFinite Θ
  have hfε (ε : ℝ) (θ : Θ) : (fun x => f θ x + ε * u θ x) ∈ measurableLinearGrowth :=
    add_mem (hf θ) (Submodule.smul_mem _ ε (mem_measurableLinearGrowth.2
      ⟨hu θ, isBigO_one_add_abs_of_forall_abs_le (hB θ)⟩))
  have hκ : IsPathContinuous 1 fun p => α / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
      ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν) := by
    simp only [integral_fintype (μ := ν) .of_finite]
    exact fun q p hq hp hlim => ((tendsto_finsetSum _ fun θ _ =>
      (isPathContinuous_integral_comp (hKc θ) 1 hq hp hlim).const_smul _).const_sub
        _).const_mul _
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
  have hI {g : Θ → ℝ → ℝ} (hg : ∀ θ, g θ ∈ measurableLinearGrowth) :=
    IsIntegrableActivation.of_finite (ν := ν) hg
  have hO {g : Θ → ℝ → ℝ} (hg : ∀ θ, g θ ∈ measurableLinearGrowth) :
      ∀ᵐ θ ∂ν, g θ =O[⊤] fun x => 1 + |x| := ae_of_all _ fun θ => (hg θ).2
  obtain ⟨p, hp, hpP, hmin, hlim⟩ :=
    (((hI hf).isPathContinuous_integral_monotonePathRecursion (hO hf)).const_mul
      α).exists_isMinimizer_tendsto_sub_div hκ
      ((hI hf).coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath (hO hf) hα.le).symm
      (fun ε => ((hI (hfε ε)).coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath
        (hO (hfε ε)) hα.le).symm)
      (c := fun ε => ε * (α * ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν))
      (eventually_mem_nhdsWithin.mono fun ε hε => sq_pos_of_ne_zero hε) hs hr
      (.of_forall fun ε q hq => by
        have h := mul_le_mul_of_nonneg_left (abs_integral_monotonePathRecursion_add_const_mul_sub_le
          (ν := ν) hfu hu hB hKc hK hq ε) hα.le
        rw [← abs_of_pos hα, ← abs_mul, abs_of_pos hα] at h
        refine (congrArg abs ?_).trans_le h
        ring)
  refine ⟨p, hp, hpP, fun p' hp' h' => ?_, hlim⟩
  have h1 := (mul_le_mul_iff_of_pos_left (by positivity)).1 (hmin p' hp' h')
  linarith

end SpinGlasses
