/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.EMetricSpace.Lipschitz
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfDenseSpan
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianTrigonometric
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.DenseSpanPow
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ActivationMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternCriterion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The law of the overlap in the presence of weak patterns

This file proves that the law of the overlap `R₁₂` of two replicas of the Ising perceptron converges
to the law of the minimizer `p₀` of the variational problem, if the minimizer is unique. The
minimizer need not be constant, so this is also a statement about the phase without replica
symmetry. The minimizer is unique for all convex Lipschitz activation functions and all densities,
by `ActivationMinimizerUniqueness.lean`. The Gibbs measure contains extra patterns with weak
activation functions `ε u`. Their number is a positive fraction of the number of spins, and `ε → 0`
after `N → ∞`.

For standard Gaussian variables `X`, `Y` with the covariance `r` the function
`u(x) = sin (√n x) + cos (√n x)` has `𝔼 u(X) u(Y) = exp (n (r - 1))`. So the weak patterns with all
`n ≥ 1` give the limits of the means of `exp (n R₁₂)`. These functions and the constants have a
dense span in `C([-1, 1], ℝ)`, so they determine the limit law.

## Main results

* `SpinGlasses.tendsto_integral_comp_overlap_weak_patterns_of_dense_span`: weak functions with a
  dense span of the overlap functions.
* `SpinGlasses.isMinimizer_of_tendsto_integral_comp_overlap_weak_patterns`: the converse. If the law
  of the overlap converges to the law of a path for all strengths of the weak patterns, then this
  path is a minimizer.
* `SpinGlasses.dense_span_overlapFunction_sin_add_cos`,
  `SpinGlasses.tendsto_integral_comp_overlap_weak_patterns`: the functions `sin + cos` above.
* `SpinGlasses.exists_isMonotonePath_forall_tendsto_integral_comp_overlap_of_convexOn`,
  `SpinGlasses.tendsto_integral_comp_overlap_of_convexOn`: convex activation functions, random or
  not, without a hypothesis on the minimizer.
* `SpinGlasses.exists_seq_forall_tendsto_integral_comp_overlap`: one sequence `ε = e N → 0` for all
  test functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν] {f u K : Θ → ℝ → ℝ} {B α : ℝ} {M : ℕ → ℕ} {p₀ : ℝ → ℝ}

omit [MeasurableSingletonClass Θ] in
/-- The mean law of the overlap of two replicas, as a probability measure on `[-1, 1]`. -/
theorem exists_probabilityMeasure_integral_eq_overlap {F : Θ → ℝ → ℝ}
    (hF : Measurable (uncurry F)) (N m : ℕ) : ∃ Λ : ProbabilityMeasure (Icc (-1 : ℝ) 1),
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 1) → ∫ r, φ r ∂Λ.toMeasure =
        ∫ x, ∫ σ, ∫ σ', φ overlap[N, σ, σ'] ∂typedGibbs[N, F, x] ∂typedGibbs[N, F, x]
          ∂(Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) := by
  have hG := measurable_typedGibbs_patterns hF N m
  have hP := isProbabilityMeasure_bind (m := Measure.pi fun _ : Fin m => typedPatternLaw[ν, N])
    (Measure.measurable_prod_family hG hG).aemeasurable (ae_of_all _ fun x => inferInstance)
  let X (s : (Fin N → ℤˣ) × (Fin N → ℤˣ)) : Icc (-1 : ℝ) 1 :=
    ⟨overlap[N, s.1, s.2], overlap_mem_Icc s.1 s.2⟩
  have hX : Measurable X := measurable_of_finite _
  refine ⟨⟨_, (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP⟩, fun φ hφ => ?_⟩
  let ψ : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun r => φ r, continuousOn_iff_continuous_domRestrict.1 hφ⟩
  exact (integral_map hX.aemeasurable ψ.continuous.aestronglyMeasurable).trans
    (Measure.integral_bind_prod hG hG (ψ.continuous.measurable.comp hX).stronglyMeasurable
      fun s => ψ.norm_coe_le_norm _)

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- The law of the values of a monotone path, as a probability measure on `[-1, 1]`. -/
theorem IsMonotonePath.exists_probabilityMeasure_integral_eq (hp₀ : IsMonotonePath 1 p₀) :
    ∃ Λ : ProbabilityMeasure (Icc (-1 : ℝ) 1), ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 1) →
      ∫ r, φ r ∂Λ.toMeasure = ∫ r in (0 : ℝ)..1, φ (p₀ r) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let Y (r : ℝ) : Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num) (p₀ r)
  have hY : AEMeasurable Y (volume.restrict (Ioo (0 : ℝ) 1)) :=
    continuous_projIcc.measurable.comp_aemeasurable hp₀.aemeasurable
  refine ⟨⟨_, (Measure.isProbabilityMeasure_map_iff hY).2 this⟩, fun φ hφ => ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (integral_map hY (continuousOn_iff_continuous_domRestrict.1 hφ).aestronglyMeasurable).trans
    (setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
  have h := hp₀.mem_Icc r hr
  simp only [domRestrict_apply, Y,
    projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ⟨by linarith [h.1], h.2⟩]

/-- Two monotone paths are equal almost everywhere if the continuous functions have the same means
along both paths. -/
theorem IsMonotonePath.ae_eq_of_forall_integral_comp_eq {p : ℝ → ℝ} (hp : IsMonotonePath 1 p)
    (hp₀ : IsMonotonePath 1 p₀) (h : ∀ φ : ℝ → ℝ, Continuous φ →
      ∫ r in (0 : ℝ)..1, φ (p r) = ∫ r in (0 : ℝ)..1, φ (p₀ r)) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p₀ := by
  refine ae_eq_of_monotoneOn_of_map_eq hp.aemeasurable hp₀.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) hp.monotoneOn hp₀.monotoneOn ?_
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map hp.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map hp₀.aemeasurable φ.continuous.aestronglyMeasurable]
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using
    h φ φ.continuous

/-- **The law of the overlap converges if the overlap functions have a dense span.** Let `f` be an
integrable activation, and let `u` be bounded weak functions with `f θ = 0` or `u θ = 0` for every
`θ`. Let `K θ` be the overlap function of `u θ`. Suppose that the constant `1` and the functions
`K θ` of the types of positive probability have a dense span in `C([-1, 1], ℝ)`, and that every
minimizer of the variational problem for `f` is equal to `p₀` almost everywhere. Then
`𝔼⟨φ(R₁₂)⟩ → ∫ φ(p₀(r)) dr` for every continuous function `φ` on `[-1, 1]`, first for `N → ∞` and
then for `ε → 0`. -/
theorem tendsto_integral_comp_overlap_weak_patterns_of_dense_span
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r, ψ r = K θ r}) : Set C(Icc (-1 : ℝ) 1, ℝ))) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 1)) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r))) := by
  choose Λ hΛ using fun q : ℝ × ℕ => exists_probabilityMeasure_integral_eq_overlap (ν := ν)
    (hf.add_const_mul hu hB q.1).measurable q.2 (M q.2)
  obtain ⟨Λ₀, hΛ₀⟩ := hp₀.exists_probabilityMeasure_integral_eq
  have key : Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Λ₀) := by
    refine ProbabilityMeasure.tendsto_of_dense_span hd ?_
    rintro ψ (rfl | ⟨θ, hθ, h⟩)
    · simp
    have hKc := continuousOn_overlapFunction (hu.comp measurable_prodMk_left) (hB θ) (hK θ)
    simp only [h, hΛ _ _ hKc, hΛ₀ _ hKc]
    refine tendsto_integral_overlap_weak_patterns_of_forall_eq hf hfu hu hB hK hα hM hθ
      fun p hp hpP => ?_
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((huniq p hp hpP).mono fun r hr => congrArg (K θ) hr)
  let Φ : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun r => φ r, continuousOn_iff_continuous_domRestrict.1 hφ⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 key
    (BoundedContinuousFunction.mkOfCompact Φ)
  exact ((hΛ₀ φ hφ) ▸ h).congr fun q => hΛ q φ hφ

omit [MeasurableSingletonClass Θ] in
/-- **If the law of the overlap converges to the law of a path, then this path is a minimizer.** Let
`f`, `u` and `K` be as in `tendsto_integral_comp_overlap_weak_patterns_of_dense_span`. Suppose that
`𝔼⟨φ(R₁₂)⟩ → ∫ φ(p₀(r)) dr` for the activation functions `f θ + ε v θ u θ`, all measurable strengths
`v` with values in `(0, 1]` and all continuous functions `φ`. Then the path `p₀` is a minimizer of
the variational problem for `f`. The minimizer need not be unique. -/
theorem isMinimizer_of_tendsto_integral_comp_overlap_weak_patterns
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r, ψ r = K θ r}) : Set C(Icc (-1 : ℝ) 1, ℝ))) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hp₀ : IsMonotonePath 1 p₀)
    (h : ∀ v : Θ → ℝ, Measurable v → (∀ θ, v θ ∈ Ioc 0 1) → ∀ φ : ℝ → ℝ,
      ContinuousOn φ (Icc (-1) 1) →
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r)))) :
    ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
      randomPerceptronParisiValue ν f α := by
  have hKc (θ : Θ) := continuousOn_overlapFunction (hu.comp measurable_prodMk_left) (hB θ) (hK θ)
  obtain ⟨p, hp, hpP, hpK⟩ := exists_isMinimizer_ae_integral_eq_of_tendsto (ν := ν) hf hfu hu hB hK
    hα hM fun v hvm hv => ae_of_all _ fun θ => h v hvm hv (K θ) (hKc θ)
  obtain ⟨Λ, hΛ⟩ := hp.exists_probabilityMeasure_integral_eq
  obtain ⟨Λ₀, hΛ₀⟩ := hp₀.exists_probabilityMeasure_integral_eq
  -- the laws of the two paths have the same integrals of functions with a dense span
  have e : Λ.toMeasure = Λ₀.toMeasure := Measure.ext_of_integral_eq_of_dense_span hd (by
    rintro ψ (rfl | ⟨θ, hθ, hψ⟩)
    · simp
    simp only [hψ, hΛ _ (hKc θ), hΛ₀ _ (hKc θ)]
    by_contra hne
    exact hθ (by rw [measureReal_def, measure_mono_null (singleton_subset_iff.2 hne)
      (ae_iff.1 hpK), ENNReal.toReal_zero]))
  have hae := hp.ae_eq_of_forall_integral_comp_eq hp₀ fun φ hφ => by
    rw [← hΛ φ hφ.continuousOn, e, hΛ₀ φ hφ.continuousOn]
  rw [← hpP, (hf.isPathContinuous_integral_monotonePathRecursion.const_mul α).congr_ae hp hp₀ hae,
    isingEntropy_congr_ae hae]

omit [IsProbabilityMeasure ν] [MeasurableSingletonClass Θ] in
/-- **Weak functions with a dense span of the overlap functions.** Let the types `i n` have positive
probability and the functions `a n (sin (√(n + 1) x) + cos (√(n + 1) x))` with `a n ≠ 0`. Their
overlap functions are multiples of `exp ((n + 1) r)`. With the constant `1`, the overlap functions
of the types of positive probability have a dense span in `C([-1, 1], ℝ)`. -/
theorem dense_span_overlapFunction_sin_add_cos {i : ℕ → Θ} {a : ℕ → ℝ}
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) :
    Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) | ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r, ψ r =
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))}) : Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  let E : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun r => Real.exp r, by fun_prop⟩
  refine (ContinuousMap.dense_span_range_pow_of_injective (f := E) fun r s h =>
    Subtype.ext (Real.exp_injective h)).mono (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  rcases n with _ | n
  · simpa using Submodule.subset_span (mem_insert _ _)
  -- the overlap function of the type `i n` is a multiple of `exp ((n + 1) r)`
  have hc : a n ^ 2 * Real.exp (-(n + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ha n)) (Real.exp_ne_zero _)
  have h : (a n ^ 2 * Real.exp (-(n + 1))) • E ^ (n + 1) ∈ Submodule.span ℝ (insert 1
      {ψ : C(Icc (-1 : ℝ) 1, ℝ) | ∃ θ, ν.real {θ} ≠ 0 ∧ ∀ r, ψ r =
        ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))}) := by
    refine Submodule.subset_span (.inr ⟨i n, hν n, fun r => ?_⟩)
    simp only [hi, mul_mul_mul_comm (a n), integral_const_mul]
    rw [integral_sin_add_cos_mul_sin_add_cos_gaussianReal _ r.property,
      Real.sq_sqrt (by positivity)]
    simp only [smul_apply, pow_apply, E, ContinuousMap.coe_mk, smul_eq_mul, ← Real.exp_natCast_mul]
    rw [mul_assoc, ← Real.exp_add, ← sq]
    push_cast
    ring_nf
  exact (Submodule.smul_mem_iff _ hc).1 h

/-- **The law of the overlap converges to the law of the unique minimizer.** Let the types `i n`
have positive probability and the weak functions `a n (sin (√(n + 1) x) + cos (√(n + 1) x))` with `a
n ≠ 0`, as in `dense_span_overlapFunction_sin_add_cos`. If every minimizer of the variational
problem for `f` is equal to `p₀` almost everywhere, then `𝔼⟨φ(R₁₂)⟩ → ∫ φ(p₀(r)) dr` for every
continuous function `φ`. The minimizer need not be constant. -/
theorem tendsto_integral_comp_overlap_weak_patterns
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) {i : ℕ → Θ} {a : ℕ → ℝ}
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 1)) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r))) :=
  tendsto_integral_comp_overlap_weak_patterns_of_dense_span hf hfu hu hB (fun _ _ _ => rfl)
    (dense_span_overlapFunction_sin_add_cos hi ha hν) hα hM hp₀ huniq hφ

/-- **The law of the overlap for random convex activation functions.** Let almost every `f θ` be
convex and Lipschitz with a square integrable Lipschitz constant. In the presence of the weak
patterns of `tendsto_integral_comp_overlap_weak_patterns` the law of the overlap converges to the
law of the minimizer `p₀`, for every density `α > 0`. -/
theorem exists_isMonotonePath_forall_tendsto_integral_comp_overlap_of_convexOn
    {L : Θ → ℝ≥0}
    (hf : IsIntegrableActivation ν f) (hL2 : Integrable (fun θ => (L θ : ℝ) ^ 2) ν)
    (hL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) {i : ℕ → Θ} {a : ℕ → ℝ}
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∃ p₀, IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 1) →
        Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ']
          ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
          ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
          ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
        (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r))) := by
  obtain ⟨p₀, hp₀, h⟩ := hf.exists_isMonotonePath_eq_randomPerceptronParisiValue hα.le
  exact ⟨p₀, hp₀, h, fun φ hφ => tendsto_integral_comp_overlap_weak_patterns hf hfu hu hB hi ha hν
    hα hM hp₀ (fun p hp hpP => hf.ae_eq_of_add_isingEntropy_eq_randomPerceptronParisiValue hL2 hL
      hconv hα.le hp hp₀ hpP h) hφ⟩

/-- **The law of the overlap of the Ising perceptron with a convex Lipschitz activation.** The
patterns of the type `0` have the activation function `f 0`, which is convex and Lipschitz, and
their density is `α`. The patterns of the type `n ≥ 1` have the weak function
`ε (sin (√n x) + cos (√n x))`. Let `p₀` be the minimizer of the variational problem for `f 0` and
`α`. Then `𝔼⟨φ(R₁₂)⟩ → ∫ φ(p₀(r)) dr` for every continuous function `φ`, first for `N → ∞` and then
for `ε → 0`. There is no condition on the density and no derivative of `f 0`. -/
theorem tendsto_integral_comp_overlap_of_convexOn {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ n, ν.real {n} ≠ 0) {f u : ℕ → ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (f 0))
    (hconv : ConvexOn ℝ univ (f 0)) (hf0 : ∀ n, n ≠ 0 → f n = 0) (hu0 : u 0 = 0)
    (hu : ∀ n, n ≠ 0 → u n = fun x => Real.sin (√n * x) + Real.cos (√n * x)) {β : ℝ}
    (hβ : 0 < β) (hα : α = β * ν.real {0})
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β)) (hp₀ : IsMonotonePath 1 p₀)
    (h : ((α * monotonePathRecursion (f 0) 1 p₀ : ℝ) : EReal) + isingEntropy p₀ =
      perceptronParisiValue (f 0) α) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 1)) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun n x => f n x + q.1 * u n x, x]
        ∂typedGibbs[q.2, fun n x => f n x + q.1 * u n x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r))) := by
  have hg : f 0 ∈ measurableLinearGrowth := ⟨hL.continuous.measurable, hL.isBigO_one_add_abs⟩
  refine tendsto_integral_comp_overlap_weak_patterns (i := fun n => n + 1) (a := fun _ => 1)
    (B := 2) (isIntegrableActivation_of_forall_ne (o := 0) hg hf0) (fun n => ?_)
    (measurable_from_prod_countable_right fun n => ?_) (fun n x => ?_) (fun n => ?_)
    (fun _ => one_ne_zero) (fun n => hν (n + 1)) hβ hM hp₀ (fun p hp hpP => ?_) hφ
  · exact (eq_or_ne n 0).symm.imp (hf0 n) fun hn => by rw [hn, hu0]
  · suffices h : Measurable (u n) from h
    rcases eq_or_ne n 0 with rfl | hn
    · exact hu0 ▸ measurable_const
    · rw [hu n hn]
      fun_prop
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [hu0]
    · rw [hu n hn]
      exact (abs_add_le _ _).trans (by
        linarith [Real.abs_sin_le_one (√n * x), Real.abs_cos_le_one (√n * x)])
  · simp [hu _ n.succ_ne_zero]
  · rw [randomPerceptronParisiValue_eq_of_forall_ne (o := 0) hg hf0 hβ.le,
      integral_monotonePathRecursion_eq_mul_of_forall_ne hf0 hp, ← mul_assoc, ← hα] at hpP
    exact ae_eq_of_add_isingEntropy_eq_perceptronParisiValue hL hconv
      (hα ▸ mul_nonneg hβ.le measureReal_nonneg) hp hp₀ hpP h

omit [MeasurableSingletonClass Θ] in
/-- **One sequence of strengths for all test functions.** Suppose that `𝔼⟨φ(R₁₂)⟩` converges to
`∫ φ(p₀(r)) dr`, first for `N → ∞` and then for `ε → 0`, for all continuous functions `φ` and the
activation functions `F ε`. Then there are strengths `e N > 0` with `e N → 0`, which do not depend
on `φ`, such that the same is true for `N → ∞` with the activation functions `F (e N)`. So the weak
patterns change the energy by `o(N)`. The rate of `e N` is not given. -/
theorem exists_seq_forall_tendsto_integral_comp_overlap {F : ℝ → Θ → ℝ → ℝ}
    (hF : ∀ ε, Measurable (uncurry (F ε))) (hp₀ : IsMonotonePath 1 p₀)
    (h : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 1) →
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ'] ∂typedGibbs[q.2, F q.1, x]
        ∂typedGibbs[q.2, F q.1, x] ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]))
          ((𝓝[≠] 0).curry atTop) (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r)))) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝[>] 0) ∧ ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 1) →
      Tendsto (fun N => ∫ x, ∫ σ, ∫ σ', φ overlap[N, σ, σ'] ∂typedGibbs[N, F (e N), x]
        ∂typedGibbs[N, F (e N), x] ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]))
          atTop (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r))) := by
  choose Λ hΛ using fun (ε : ℝ) (N : ℕ) =>
    exists_probabilityMeasure_integral_eq_overlap (ν := ν) (hF ε) N (M N)
  obtain ⟨Λ₀, hΛ₀⟩ := hp₀.exists_probabilityMeasure_integral_eq
  have h1 : (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ (𝓝[≠] 0).curry atTop := fun s hs =>
    (mem_curry_iff.1 hs).filter_mono (nhdsWithin_mono 0 fun _ hx => ne_of_gt (mem_Ioi.1 hx))
  have key : Tendsto (fun q : ℝ × ℕ => Λ q.1 q.2) ((𝓝[>] 0).curry atTop) (𝓝 Λ₀) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun ψ => ?_
    have hψ : ContinuousOn (IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ψ) (Icc (-1) 1) :=
      ψ.continuous.Icc_extend'.continuousOn
    have e (r : Icc (-1 : ℝ) 1) : ψ r = IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ψ r :=
      (IccExtend_val _ _ r).symm
    simp only [e, hΛ _ _ _ hψ, hΛ₀ _ hψ]
    exact (h _ hψ).mono_left h1
  obtain ⟨e, he, h2⟩ := Tendsto.exists_seq_tendsto_of_curry (F := Λ) key
  refine ⟨e, he, fun φ hφ => ?_⟩
  let Φ : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun r => φ r, continuousOn_iff_continuous_domRestrict.1 hφ⟩
  exact ((hΛ₀ φ hφ) ▸ ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2
    (BoundedContinuousFunction.mkOfCompact Φ)).congr fun N => hΛ _ N φ hφ

end SpinGlasses
