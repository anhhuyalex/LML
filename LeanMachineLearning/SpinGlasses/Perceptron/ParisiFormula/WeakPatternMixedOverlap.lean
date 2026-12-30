/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfDenseSpan
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalPerturbation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternMinimizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternMixedTerm
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlapLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The law of the overlap with many weak patterns

Consider the Ising perceptron with random activation functions `f θ`, and add `N / ε²` patterns with
the weak activation functions `ε u θ`. By `WeakPatternMixedTerm.lean` the free energy converges,
first for `N → ∞` and then for `ε → 0`, to the infimum over the monotone paths `q` of

`∫ V_{f θ}(q) dν + ½ (∫ 𝔼 u θ (G)² dν' - ∫ ∫ K θ (q(s)) ds dν') + S(q)`,

where `K θ r` is the mean of `u θ X u θ Y` for two standard Gaussian variables with the covariance
`r`. The weak patterns act as a Gaussian energy of order `N`. So this is a model with a mixed
`p`-spin term of a fixed strength, and the strength does not go to `0`.

This file proves that the law of the overlap `R₁₂` of two replicas converges to the law of the
minimizer `p₀` of this problem, if the minimizer is unique and the functions `K θ` have a dense
span. The proof is the one of `WeakPatternLimit.lean`. Multiply `u θ` by `1 + (y - 1) s θ`. The free
energy is a convex function of `y`, and its derivative at `y = 1` is given by the mean of
`∫ s θ K θ (R₁₂) dν'`. The limit is differentiable at `y = 1`, and the minimizer determines the
derivative. Here no second-order expansion of the variational value is necessary, because the limit
itself depends on `y`.

## Main results

* `SpinGlasses.hasDerivAt_isingParisiValue_overlapFunction`: the derivative of the variational value
  in the strengths of the weak functions.
* `SpinGlasses.tendsto_integral_overlap_add_smul_measure`: the limit of the mean of
  `∫ s θ K θ (R₁₂) dν'`, if this quantity has the same value at all minimizers.
* `SpinGlasses.tendsto_integral_comp_overlap_add_smul_measure_of_dense_span`: the limit of the law
  of the overlap for a unique minimizer.
* `SpinGlasses.exists_isMonotonePath_forall_tendsto_integral_comp_overlap_add_smul_measure`: the
  same limit for convex Lipschitz functions `f θ`, where the minimizer is always unique.

## References

* The method is the one of D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer 2013,
  Section 3.7, for mixed `p`-spin models. No source was found for the perceptron.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Asymptotics
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν ν' : Measure Θ} {f u K : Θ → ℝ → ℝ} {s : Θ → ℝ} {B : ℝ}

/-! ### The derivative of the variational value -/

/-- The new term of the variational problem as a quadratic function of the strength `y`. -/
private theorem integral_sq_weak_sub_eq [IsFiniteMeasure ν'] (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {p : ℝ → ℝ}
    (hp : IsMonotonePath 1 p) (y : ℝ) :
    (∫ θ, ∫ x, ((1 + (y - 1) * s θ) * u θ x) ^ 2 ∂gaussianReal 0 1 ∂ν') -
        ∫ θ, (∫ r in (0 : ℝ)..1, (1 + (y - 1) * s θ) ^ 2 * K θ (p r)) ∂ν' =
      (∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') - ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν' +
        (y - 1) * (2 * ((∫ θ, s θ * ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, s θ * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν')) +
        (y - 1) ^ 2 * ((∫ θ, s θ * (s θ * ∫ x, u θ x ^ 2 ∂gaussianReal 0 1) ∂ν') -
          ∫ θ, s θ * (s θ * (∫ r in (0 : ℝ)..1, K θ (p r))) ∂ν') := by
  simp only [mul_pow, integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_one_add_mul_sq_mul hsm hs (integrable_integral_pow hu hB 2),
    integral_one_add_mul_sq_mul hsm hs (integrable_integral_overlapFunction hu hB hK hp)]
  ring

/-- A bound of a mean over the types with the factor `s θ ^ 2`. -/
private theorem abs_integral_mul_mul_le [IsFiniteMeasure ν'] {g : Θ → ℝ} {C : ℝ}
    (hs : ∀ θ, |s θ| ≤ 1) (hg : ∀ θ, |g θ| ≤ C) :
    |∫ θ, s θ * (s θ * g θ) ∂ν'| ≤ C * ν'.real univ := by
  have h (x : ℝ) (θ : Θ) : |s θ * x| ≤ |x| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (hs θ))
  exact norm_integral_le_of_norm_le_const (f := fun θ => s θ * (s θ * g θ)) (ae_of_all _ fun θ =>
    (h _ θ).trans ((h _ θ).trans (hg θ)))

/-- The functional with the new term is continuous along monotone paths. -/
private theorem isPathContinuous_add_weak [IsFiniteMeasure ν']
    {V : (ℝ → ℝ) → ℝ} (hV : IsPathContinuous 1 V) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (c : ℝ) :
    IsPathContinuous 1 fun p => V p +
      1 / 2 * (c - ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν') := fun q p hq hp hlim => by
  have h := isPathContinuous_integral_mul_comp_integral_overlapFunction (ν := ν') hu hB hK
    (integrable_const (1 : ℝ)) continuous_id hq hp hlim
  simp only [one_mul, id] at h
  exact (hV hq hp hlim).add ((h.const_sub c).const_mul _)

/-- The weak functions with changed strengths are measurable, they are bounded, and their overlap
functions are multiples of the old ones. -/
private theorem strength_mul_properties (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (y : ℝ) :
    Measurable (uncurry fun θ x => (1 + (y - 1) * s θ) * u θ x) ∧
      (∀ θ x, |(1 + (y - 1) * s θ) * u θ x| ≤ (1 + |y - 1|) * B) ∧
      ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, (1 + (y - 1) * s θ) * u θ z.1 *
        ((1 + (y - 1) * s θ) * u θ (r * z.1 + √(1 - r ^ 2) * z.2))
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = (1 + (y - 1) * s θ) ^ 2 * K θ r := by
  refine ⟨(((hsm.comp measurable_fst).const_mul (y - 1)).const_add 1).mul hu, fun θ x =>
    abs_mul_le_mul_of_abs_le ((abs_add_le _ _).trans ?_) (hB θ x), fun θ r hr => ?_⟩
  · rw [abs_one, abs_mul]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (hs θ)) 1
  · rw [← hK θ r hr, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-- **The derivative of the variational value in the strengths.** Consider the variational problem
with the term of many weak patterns, and multiply the weak functions `u θ` by `1 + (y - 1) s θ`.
Suppose that all minimizers `p` for `y = 1` have the same value `ℓ` of
`∫ s θ ∫ K θ (p(r)) dr dν'`. Then the variational value has at `y = 1` the derivative
`∫ s θ 𝔼 u θ (G)² dν' - ℓ`. The function `f` need not be convex. -/
theorem hasDerivAt_isingParisiValue_overlapFunction [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {ℓ : ℝ}
    (hℓ : ∀ p, IsMonotonePath 1 p → ((∫ θ, monotonePathRecursion (f θ) 1 p ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν') : ℝ) : EReal) + isingEntropy p =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) →
      ∫ θ, s θ * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν' = ℓ) :
    HasDerivAt (fun y => isingParisiValue fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, ((1 + (y - 1) * s θ) * u θ x) ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, (1 + (y - 1) * s θ) ^ 2 * K θ (stepPath k ζ q r)) ∂ν'))
      ((∫ θ, s θ * ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') - ℓ) 1 := by
  have hw (y : ℝ) := strength_mul_properties hu hB hsm hs hK y
  have hV (y : ℝ) := isPathContinuous_add_weak (ν' := ν')
    hf.isPathContinuous_integral_monotonePathRecursion (hw y).1 (hw y).2.1 (hw y).2.2
      (∫ θ, ∫ x, ((1 + (y - 1) * s θ) * u θ x) ^ 2 ∂gaussianReal 0 1 ∂ν')
  have hκ : IsPathContinuous 1 fun p => (∫ θ, s θ * ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
      ∫ θ, s θ * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν' := fun q p hq hp hlim =>
    (isPathContinuous_integral_mul_comp_integral_overlapFunction (ν := ν') hu hB hK (.of_bound
      hsm.aestronglyMeasurable 1 (ae_of_all _ hs)) continuous_id hq hp hlim).const_sub _
  refine (hV 1).hasDerivAt_iInf_of_forall_eq (r := fun y => (y - 1) ^ 2 *
    (B ^ 2 * ν'.real univ)) hκ (fun y => ((hV y).coe_isingParisiValue_eq_iInf
      fun k ζ q hq hq1 => ?_).symm) ?_ ?_ ?_
  · rw [hf.integral_monotonePathRecursion_stepPath hq hq1]
  · exact ((isLittleO_pow_sub_sub (1 : ℝ) one_lt_two).const_mul_left
      (B ^ 2 * ν'.real univ)).congr_left fun y => by rw [Real.norm_eq_abs, sq_abs, mul_comm]
  · refine .of_forall fun y p hp => ?_
    rw [integral_sq_weak_sub_eq hu hB hsm hs hK hp, integral_sq_weak_sub_eq hu hB hsm hs hK hp]
    have h1 := abs_integral_mul_mul_le (ν' := ν') hs fun θ => (abs_integral_le_of_forall_abs_le
      (gaussianReal 0 1) fun x =>
        (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hB θ x) 2))
    have h2 := abs_integral_mul_mul_le (ν' := ν') hs fun θ =>
      abs_integral_overlapFunction_le (hB θ) (hK θ) hp
    refine (congrArg abs ?_).trans_le ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2))
        (abs_nonneg ((y - 1) ^ 2 / 2)))) |>.trans_eq ?_
    · ring
    · rw [abs_of_nonneg (by positivity)]
      ring
  · intro p hp h
    rw [hℓ p hp (by simpa using h)]

/-! ### The limit of the overlap -/

/-- **From the derivatives to the overlap.** Let `b ε² D` be equal to `c₁ + ε (c₂ - X)` up to
`C b ε⁴`, and let the derivative `r ε D - c₁ / ε` converge to `c₂ - ℓ`. If `b / r → 1`,
`(1 - b / r) / ε → 0` and `b |ε|³ → 0`, then `X → ℓ`. -/
private theorem tendsto_of_tendsto_rescaled_deriv_mul {ι : Type*} {l : Filter ι} {ε r b D X : ι → ℝ}
    {c₁ c₂ C ℓ : ℝ} (hε0 : ∀ᶠ i in l, ε i ≠ 0) (hr0 : ∀ᶠ i in l, r i ≠ 0)
    (hb : Tendsto (fun i => b i / r i) l (𝓝 1))
    (hbε : Tendsto (fun i => (1 - b i / r i) / ε i) l (𝓝 0))
    (hb3 : Tendsto (fun i => b i * |ε i| ^ 3) l (𝓝 0))
    (hX : ∀ᶠ i in l, |b i * ε i ^ 2 * D i - (c₁ + ε i * (c₂ - X i))| ≤ C * (b i * ε i ^ 4))
    (hD : Tendsto (fun i => r i * (D i * ε i) - c₁ / ε i) l (𝓝 (c₂ - ℓ))) :
    Tendsto X l (𝓝 ℓ) := by
  have h2 : Tendsto (fun i => (b i * ε i ^ 2 * D i - (c₁ + ε i * (c₂ - X i))) / ε i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hb3.const_mul C)
    filter_upwards [hX, hε0] with i h h0
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 h0)]
    refine h.trans_eq ?_
    rw [← Even.pow_abs (show Even 4 by decide)]
    ring
  have h := ((h2.const_add c₂).sub (hD.mul hb)).add (hbε.const_mul c₁)
  simp only [add_zero, mul_one, mul_zero, sub_sub_cancel] at h
  refine h.congr' ?_
  filter_upwards [hε0, hr0] with i h0 h0'
  field_simp
  ring

/-- Let `b ρ = ν + ε⁻² ν'`. The mean under `ρ` of a function that is `0` almost everywhere for `ν`
is `(b ε²)⁻¹` times the mean under `ν'`. -/
private theorem integral_eq_inv_mul_of_smul_eq_add {ρ : Measure Θ} {b ε : ℝ} (hb : 0 < b)
    (hρ : ENNReal.ofReal b • ρ = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν') {g : Θ → ℝ}
    (h0 : ∀ᵐ θ ∂ν, g θ = 0) (hg : Integrable g ν') :
    ∫ θ, g θ ∂ρ = (b * ε ^ 2)⁻¹ * ∫ θ, g θ ∂ν' := by
  have h := congrArg (fun μ : Measure Θ => ∫ θ, g θ ∂μ) hρ
  rw [integral_add_measure ((integrable_zero Θ ℝ ν).congr (h0.mono fun _ h => h.symm))
    (hg.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure] at h
  simp only [integral_eq_zero_of_ae h0, zero_add, ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg ε)), smul_eq_mul] at h
  rw [mul_inv, mul_assoc, ← h, inv_mul_cancel_left₀ hb.ne']

/-- The total density `β ε` of the patterns is of order `ε⁻²`. -/
private theorem tendsto_mul_abs_pow_three [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {ρ : ℝ → Measure Θ} [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν') :
    Tendsto (fun ε => β ε * |ε| ^ 3) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => |ε| ^ 3 * ν.real univ + |ε| * ν'.real univ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine h.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have hε : ε ≠ 0 := hε
  have := ν'.smul_finite (ENNReal.ofReal_ne_top (r := (ε ^ 2)⁻¹))
  have h1 := congrArg (fun μ : Measure Θ => μ.real univ) (hρ ε hε)
  rw [measureReal_add_apply] at h1
  simp only [measureReal_ennreal_smul_apply, probReal_univ, mul_one,
    ENNReal.toReal_ofReal (hβ ε hε).le, ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg ε))] at h1
  simp only [h1]
  rw [← sq_abs ε]
  have := abs_pos.2 hε
  field_simp

/-- **The derivative of the mean free energy** in the strength of the weak functions, for the law
`ρ` of the types with `b ρ = ν + ε⁻² ν'`. The error of the expansion is multiplied by `b ε²`. -/
private theorem exists_hasDerivAt_and_abs_mul_sub_le [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    {b ε : ℝ} (hb : 0 < b) (hε : ε ≠ 0)
    (hρ : ENNReal.ofReal b • ρ = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν') {N : ℕ} (hN : N ≠ 0) (M : ℕ) :
    ∃ D, HasDerivAt (fun t => ∫ x, isingPatternFreeEnergy typedEnergy[N, fun θ x =>
        f θ x + ε * u θ x + t * (s θ * u θ x)] x
          ∂(Measure.pi fun _ : Fin (M + 1) => typedPatternLaw[ρ, N])) ((M + 1 : ℝ) * D) 0 ∧
      |b * ε ^ 2 * D - ((∫ θ, s θ * ∫ y, u θ y ∂gaussianReal 0 1 ∂ν') +
        ε * ((∫ θ, s θ * ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ x, ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν'
            ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
            ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
            ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ρ, N])))| ≤ B ^ 3 * (b * ε ^ 4) := by
  have hF : Integrable (uncurry f) (ρ.prod (gaussianReal 0 1)) := by
    simpa only [mul_zero, add_zero] using (isIntegrableActivation_add_of_smul_eq hf
      (u := fun _ _ => 0) (B := 0) measurable_const (by simp) (ae_of_all _ fun _ => rfl) hν'
        hb hρ).integrable
  have hfu : ∀ᵐ θ ∂ρ, f θ = 0 ∨ u θ = 0 := by
    refine (Measure.ae_ennreal_smul_measure_iff (c := ENNReal.ofReal b) (by simpa using hb)).1 ?_
    rw [hρ]
    exact ae_add_measure_iff.2 ⟨hν.mono fun _ => .inr,
      Measure.ae_smul_measure (hν'.mono fun _ => .inl) _⟩
  obtain ⟨D, hD, h⟩ := exists_hasDerivAt_integral_isingPatternFreeEnergy_weak (ν := ρ) hN
    hf.measurable hF hfu hu hB hsm hs hK M ε
  refine ⟨D, hD, ?_⟩
  have hbε : 0 < b * ε ^ 2 := mul_pos hb (sq_pos_of_ne_zero hε)
  have e {g : Θ → ℝ} (h0 : ∀ θ, u θ = 0 → g θ = 0) (hg : Integrable g ν') :=
    integral_eq_inv_mul_of_smul_eq_add hb hρ (hν.mono h0) hg
  have hs' {g : Θ → ℝ} (hg : Integrable g ν') : Integrable (fun θ => s θ * g θ) ν' :=
    hg.bdd_mul (c := 1) hsm.aestronglyMeasurable (ae_of_all _ hs)
  have hK0 (σ σ' : Fin N → ℤˣ) : ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ρ =
      (b * ε ^ 2)⁻¹ * ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν' :=
    e (fun θ hθ => by rw [← hK θ _ (overlap_mem_Icc σ σ')]; simp [hθ])
      (hs' (.of_bound (measurable_overlapFunction hu hK measurable_id measurable_const
        fun _ => overlap_mem_Icc σ σ').aestronglyMeasurable (B ^ 2)
          (ae_of_all _ fun θ => abs_overlapFunction_le (hB θ) (hK θ) (overlap_mem_Icc σ σ'))))
  simp only [hK0, integral_const_mul] at h
  rw [e (fun θ hθ => by simp [hθ]) (hs' (by simpa using integrable_integral_pow hu hB 1)),
    e (fun θ hθ => by simp [hθ]) (hs' (integrable_integral_pow hu hB 2))] at h
  have h' := mul_le_mul_of_nonneg_left h hbε.le
  rw [← abs_of_pos hbε, ← abs_mul, abs_of_pos hbε] at h'
  have key (c₁ c₂ X : ℝ) : b * ε ^ 2 * D - (c₁ + ε * (c₂ - X)) = b * ε ^ 2 * (D -
      ((b * ε ^ 2)⁻¹ * c₁ + ε * ((b * ε ^ 2)⁻¹ * c₂ -
        (b * ε ^ 2)⁻¹ * X))) := by
    linear_combination (c₁ + ε * (c₂ - X)) * mul_inv_cancel₀ hbε.ne'
  exact (congrArg abs (key _ _ _)).trans_le (h'.trans_eq (by ring))

/-- The number of patterns divided by its limit, first for `N → ∞` and then for `ε → 0`. -/
private theorem tendsto_div_and_tendsto_one_sub_div {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    {r : ℝ → ℕ → ℝ} (hr : ∀ ε ≠ 0, Tendsto (r ε) atTop (𝓝 (β ε))) :
    Tendsto (fun q : ℝ × ℕ => β q.1 / r q.1 q.2) ((𝓝[≠] 0).curry atTop) (𝓝 1) ∧
      Tendsto (fun q : ℝ × ℕ => (1 - β q.1 / r q.1 q.2) / q.1) ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  have h (ε : ℝ) (hε : ε ≠ 0) : Tendsto (fun N => β ε / r ε N) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := β ε)).div (hr ε hε) (hβ ε hε).ne'
    rwa [div_self (hβ ε hε).ne'] at h
  exact ⟨Tendsto.curry_nhds (F := fun ε N => β ε / r ε N) (G := fun _ => 1)
      (eventually_mem_nhdsWithin.mono h) tendsto_const_nhds,
    Tendsto.curry_nhds (F := fun ε N => (1 - β ε / r ε N) / ε) (G := fun _ => 0)
      (eventually_mem_nhdsWithin.mono fun ε hε => by
        simpa using ((h ε hε).const_sub 1).div_const ε) tendsto_const_nhds⟩

/-- The rescaled mean free energy converges, first for `N → ∞` and then for `ε → 0`, if the weak
functions have the factors `1 + (y - 1) s θ`. -/
private theorem tendsto_rescaled_isingPatternFreeEnergy_add_smul_measure [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε)))
    (y : ℝ) :
    Tendsto (fun q : ℝ × ℕ => (q.1 ^ 2 / q.2 * ∫ x, isingPatternFreeEnergy typedEnergy[q.2,
          fun θ x => f θ x + q.1 * u θ x + q.1 * (y - 1) * (s θ * u θ x)] x
            ∂(Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2]) - 0 -
        q.1 * ((∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν') +
          (y - 1) * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν')) / q.1 ^ 2)
      ((𝓝[≠] 0).curry atTop)
      (𝓝 (isingParisiValue fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, ((1 + (y - 1) * s θ) * u θ x) ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, (1 + (y - 1) * s θ) ^ 2 * K θ (stepPath k ζ q r)) ∂ν'))) := by
  have hw := strength_mul_properties hu hB hsm hs hK y
  have h2 := tendsto_integral_isingPatternFreeEnergy_add_smul_measure hf hw.1 hw.2.1 hw.2.2
    (hν.mono fun θ h => by funext x; simp [h]) hν' hβ hρ hM
  refine h2.congr' (((tendsto_fst.mono_left curry_le_prod).eventually
    eventually_mem_nhdsWithin).mono fun q (hq : q.1 ≠ 0) => ?_)
  have h3 (θ : Θ) (x : ℝ) : f θ x + q.1 * ((1 + (y - 1) * s θ) * u θ x) =
      f θ x + q.1 * u θ x + q.1 * (y - 1) * (s θ * u θ x) := by ring
  have h4 : ∫ θ, ∫ x, (1 + (y - 1) * s θ) * u θ x ∂gaussianReal 0 1 ∂ν' =
      (∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν') +
        (y - 1) * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν' := by
    have h5 : Integrable (fun θ => ∫ x, u θ x ∂gaussianReal 0 1) ν' := by
      simpa only [pow_one] using integrable_integral_pow hu hB 1
    have h6 : Integrable (fun θ => s θ * ∫ x, u θ x ∂gaussianReal 0 1) ν' :=
      h5.bdd_mul (c := 1) hsm.aestronglyMeasurable (ae_of_all _ hs)
    simp only [integral_const_mul]
    simp only [add_mul, one_mul, mul_assoc]
    rw [integral_add h5 (h6.const_mul _), integral_const_mul]
  simp only [h3, h4]
  have key (I c₀ c₁ : ℝ) : (q.2 : ℝ)⁻¹ * I - q.1⁻¹ * (c₀ + (y - 1) * c₁) =
      (q.1 ^ 2 / q.2 * I - 0 - q.1 * (c₀ + (y - 1) * c₁)) / q.1 ^ 2 := by
    field_simp
    ring
  exact key _ _ _

/-- **The overlap with many weak patterns.** Let `ν` and `ν'` be finite measures on the types. The
patterns of density `ν` have the activation functions `f θ`, and the patterns of density `ε⁻² ν'`
have the weak activation functions `ε u θ`. The law of the type of a pattern is `ρ ε`, and
`M ε N / N` converges to the total density `β ε`. Let `K θ` be the overlap function of `u θ`, and
let `s` be a weight with `|s| ≤ 1`. Suppose that all minimizers `p` of the variational problem with
the term of the weak patterns have the same value `ℓ` of `∫ s θ ∫ K θ (p(r)) dr dν'`. Then
`𝔼⟨∫ s θ K θ (R₁₂) dν'⟩ → ℓ`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_overlap_add_smul_measure [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε)))
    {ℓ : ℝ}
    (hℓ : ∀ p, IsMonotonePath 1 p → ((∫ θ, monotonePathRecursion (f θ) 1 p ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν') : ℝ) : EReal) + isingEntropy p =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) →
      ∫ θ, s θ * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν' = ℓ) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[q.2, σ, σ'] ∂ν'
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2]))
      ((𝓝[≠] 0).curry atTop) (𝓝 ℓ) := by
  have hsu : Measurable (uncurry fun θ x => s θ * u θ x) := (hsm.comp measurable_fst).mul hu
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have h0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.1 ≠ 0 ∧ q.2 ≠ 0 :=
    ((tendsto_fst.mono_left hle).eventually eventually_mem_nhdsWithin).and
      ((tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0))
  have hM' (ε : ℝ) (hε : ε ≠ 0) :
      Tendsto (fun N : ℕ => ((M ε N + 1 : ℕ) : ℝ) / N) atTop (𝓝 (β ε)) := by
    simpa [add_div] using (hM ε hε).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose! D hD hDX using fun (q : ℝ × ℕ) (hq : q.1 ≠ 0 ∧ q.2 ≠ 0) =>
    exists_hasDerivAt_and_abs_mul_sub_le hf hu hB hsm hs hK hν hν' (hβ q.1 hq.1) hq.1
      (hρ q.1 hq.1) hq.2 (M q.1 q.2)
  have hG := hasDerivAt_isingParisiValue_overlapFunction hf hu hB hsm hs hK hℓ
  -- the derivatives of convex functions converge
  have h1 := tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (l := (𝓝[≠] (0 : ℝ)).curry atTop)
    (a := 0) (b := 2) (x := 1) (by norm_num) (h0.mono fun q hq => convexOn_rescaled
      (convexOn_integral_isingPatternFreeEnergy_add_mul (ν := ρ q.1) (N := q.2) hq.2
        (isIntegrableActivation_add_of_smul_eq hf hu hB hν hν' (hβ q.1 hq.1)
          (hρ q.1 hq.1)).integrable (.of_bound hsu.aestronglyMeasurable B
          (ae_of_all _ fun z => (abs_mul _ _).trans_le
            ((mul_le_of_le_one_left (abs_nonneg _) (hs z.1)).trans (hB z.1 z.2))))
        (M q.1 q.2 + 1)) (n := q.1 ^ 2 / q.2) (by positivity) q.1 0 _ _ (convex_Ioo 0 2))
    (h0.mono fun q hq => hasDerivAt_rescaled (hD q hq) _ _ _ _ _)
    (fun y _ => tendsto_rescaled_isingPatternFreeEnergy_add_smul_measure hf hu hB hsm hs hK hν hν'
      hβ hρ hM' y) hG.differentiableAt
  rw [hG.deriv] at h1
  have hr := tendsto_div_and_tendsto_one_sub_div hβ hM'
  refine tendsto_of_tendsto_rescaled_deriv_mul (D := D) (h0.mono fun q hq => hq.1)
    (h0.mono fun q hq => ?_) hr.1 hr.2
    ((tendsto_mul_abs_pow_three hβ hρ).comp (tendsto_fst.mono_left hle)) (h0.mono hDX)
    (h1.congr' (h0.mono fun q hq => ?_))
  · have := hq.2
    positivity
  · have := hq.1
    push_cast
    field_simp

/-! ### The law of the overlap -/

/-- **The law of the overlap with many weak patterns.** Let `f`, `u`, `K`, `ν`, `ν'`, `ρ`, `β` and
`M` be as in `tendsto_integral_overlap_add_smul_measure`. Suppose that every minimizer of the
variational problem with the term of the weak patterns is equal to `p₀` almost everywhere. Suppose
that the constant `1` and the weighted means `∫ s θ K θ dν'` with measurable weights `|s| ≤ 1` have
a dense span in `C([-1, 1], ℝ)`. Then `𝔼⟨φ(R₁₂)⟩ → ∫ φ(p₀(r)) dr` for every continuous function `φ`
on `[-1, 1]`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_comp_overlap_add_smul_measure_of_dense_span [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) | ∃ s : Θ → ℝ,
      Measurable s ∧ (∀ θ, |s θ| ≤ 1) ∧ ∀ r, ψ r = ∫ θ, s θ * K θ r ∂ν'}) :
        Set C(Icc (-1 : ℝ) 1, ℝ)))
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε)))
    {p₀ : ℝ → ℝ} (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p → ((∫ θ, monotonePathRecursion (f θ) 1 p ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν') : ℝ) : EReal) + isingEntropy p =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) →
      p =ᵐ[volume.restrict (Ioo 0 1)] p₀)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 1)) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2]))
      ((𝓝[≠] 0).curry atTop) (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r))) := by
  choose Λ hΛ using fun q : ℝ × ℕ => exists_probabilityMeasure_integral_eq_overlap (ν := ρ q.1)
    (F := fun θ x => f θ x + q.1 * u θ x) (hf.measurable.add (hu.const_mul q.1)) q.2 (M q.1 q.2)
  obtain ⟨Λ₀, hΛ₀⟩ := hp₀.exists_probabilityMeasure_integral_eq
  have key : Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Λ₀) := by
    refine ProbabilityMeasure.tendsto_of_dense_span hd ?_
    rintro ψ (rfl | ⟨s, hsm, hs, h⟩)
    · simp
    have hψ : ContinuousOn (fun r => ∫ θ, s θ * K θ r ∂ν') (Icc (-1) 1) :=
      continuousOn_iff_continuous_domRestrict.2 (ψ.continuous.congr h)
    simp only [h, hΛ _ _ hψ, hΛ₀ _ hψ]
    rw [← integral_mul_integral_overlapFunction_comm hu hB hK
      (.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ hs)) hp₀]
    refine tendsto_integral_overlap_add_smul_measure hf hu hB hsm hs hK hν hν' hβ hρ hM
      fun p hp hpP => integral_congr_ae (ae_of_all _ fun θ => congrArg (s θ * ·) ?_)
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((huniq p hp hpP).mono fun r hr => congrArg (K θ) hr)
  let Φ : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun r => φ r, continuousOn_iff_continuous_domRestrict.1 hφ⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 key
    (BoundedContinuousFunction.mkOfCompact Φ)
  exact ((hΛ₀ φ hφ) ▸ h).congr fun q => hΛ q φ hφ

/-- If the overlap functions of the types of positive mass have a dense span with the constant `1`,
then so have the weighted means of the overlap functions. -/
theorem dense_span_integral_mul_overlapFunction [MeasurableSingletonClass Θ]
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν'.real {θ} ≠ 0 ∧ ∀ r, ψ r = K θ r}) : Set C(Icc (-1 : ℝ) 1, ℝ))) :
    Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) | ∃ s : Θ → ℝ,
      Measurable s ∧ (∀ θ, |s θ| ≤ 1) ∧ ∀ r, ψ r = ∫ θ, s θ * K θ r ∂ν'}) :
        Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  refine hd.mono (Submodule.span_le.2 ?_)
  rintro ψ (rfl | ⟨θ, hθ, h⟩)
  · exact Submodule.subset_span (mem_insert _ _)
  refine (Submodule.smul_mem_iff _ hθ).1 (Submodule.subset_span (.inr ⟨indicator {θ} 1,
    measurable_one.indicator (measurableSet_singleton θ), fun θ' => ?_, fun r => ?_⟩))
  · by_cases hθ' : θ' ∈ ({θ} : Set Θ) <;> simp [hθ']
  · have e (g : Θ → ℝ) : ∫ θ', indicator {θ} (1 : Θ → ℝ) θ' * g θ' ∂ν' = ν'.real {θ} * g θ := by
      simp only [← indicator_mul_left, Pi.one_apply, one_mul]
      rw [integral_indicator (measurableSet_singleton θ), integral_singleton, smul_eq_mul]
    rw [e fun θ' => K θ' r, smul_apply, h r, smul_eq_mul]

/-- **The law of the overlap with many weak patterns, for convex activation functions.** Let almost
every activation function `f θ` be convex and Lipschitz, with square integrable Lipschitz constants.
Let the overlap functions `K θ` of the weak functions `u θ` have a dense span, as in
`tendsto_integral_comp_overlap_add_smul_measure_of_dense_span`, and let `r ↦ ∫ K θ r dν'` be
Lipschitz on `[0, 1]`. Then the variational problem with the term of the weak patterns has a
minimizer `p₀`, and `𝔼⟨φ(R₁₂)⟩ → ∫ φ(p₀(r)) dr` for every continuous function `φ`, first for
`N → ∞` and then for `ε → 0`. -/
theorem exists_isMonotonePath_forall_tendsto_integral_comp_overlap_add_smul_measure
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) {L : Θ → ℝ≥0}
    (hL : Integrable (fun θ => (L θ : ℝ) ^ 2) ν) (hfL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ))
    (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ)) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {C : ℝ≥0} (hξ : LipschitzOnWith C (fun r => ∫ θ, K θ r ∂ν') (Icc 0 1))
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) | ∃ s : Θ → ℝ,
      Measurable s ∧ (∀ θ, |s θ| ≤ 1) ∧ ∀ r, ψ r = ∫ θ, s θ * K θ r ∂ν'}) :
        Set C(Icc (-1 : ℝ) 1, ℝ)))
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε))) :
    ∃ p₀, IsMonotonePath 1 p₀ ∧ ((∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν') : ℝ) : EReal) + isingEntropy p₀ =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 1) →
        Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', φ overlap[q.2, σ, σ']
            ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
            ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
            ∂(Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2]))
          ((𝓝[≠] 0).curry atTop) (𝓝 (∫ r in (0 : ℝ)..1, φ (p₀ r))) := by
  obtain ⟨p₀, hp₀, h⟩ := hf.exists_forall_add_overlapFunction_add_isingEntropy_eq_iff hL hfL hconv
    hu hB hK hξ (∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν')
  exact ⟨p₀, hp₀, (h p₀ hp₀).2 .rfl, fun φ hφ =>
    tendsto_integral_comp_overlap_add_smul_measure_of_dense_span hf hu hB hK hd hν hν' hβ hρ hM hp₀
      (fun p hp hpP => (h p hp).1 hpP) hφ⟩

end SpinGlasses
