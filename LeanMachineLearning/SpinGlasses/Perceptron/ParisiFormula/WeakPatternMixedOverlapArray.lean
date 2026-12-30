/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IndicatorConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConcentrationAtDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternGhirlandaGuerra
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternMinimizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternMixedOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternMixedTerm
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlapArray
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The law of all overlaps with many weak patterns

Consider the Ising perceptron with random activation functions `f θ`, and add `N / ε²` patterns with
the weak activation functions `ε u θ`. The weak patterns act as a Gaussian energy of order `N`, that
is, as a mixed `p`-spin term of a fixed strength, see `WeakPatternMixedTerm.lean`. The limits are
taken first for `N → ∞` and then for `ε → 0`. The file `WeakPatternMixedOverlap.lean` determines
the limit of the law of one overlap. This file determines the limit of the joint law of all overlaps
of infinitely many replicas.

The energy of the weak patterns of one type is concentrated on the scale `N / |ε|`, since the
limiting free energy is differentiable in the strength of these patterns. The number of these
patterns is of the order `N / ε²`. So the fluctuations are of smaller order than the number of the
patterns times `|ε|`. By the general theorems of `WeakPatternGhirlandaGuerra.lean` and
`WeakPatternOverlapArray.lean` this implies the Ghirlanda–Guerra identities for the overlap function
of the type. In contrast to a perturbation with a vanishing strength, the weak patterns change the
limiting model.

## Main results

* `SpinGlasses.tendsto_integral_integral_abs_sub_weak_add_smul_measure`: the energy of the weak
  patterns is concentrated.
* `SpinGlasses.tendsto_ghirlandaGuerra_defect_overlapArray_add_smul_measure`: the Ghirlanda–Guerra
  identities in the limit.
* `SpinGlasses.tendsto_overlapArray_pow_add_smul_measure_of_dense_span`: the convergence of the law
  of the array of the powers `R ^ d` of the overlaps, if the minimizer is unique.
* `SpinGlasses.exists_tendsto_overlapArray_pow_add_smul_measure_of_convexOn`: the same result for
  convex Lipschitz functions `f θ`, without a hypothesis on the minimizer.

## References

* The method is the one of D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer 2013,
  Section 3.7, for mixed `p`-spin models. No source was found for the perceptron.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν ν' : Measure Θ} [IsFiniteMeasure ν]
  [IsFiniteMeasure ν'] {f u K : Θ → ℝ → ℝ} {s : Θ → ℝ} {B : ℝ}

/-! ### The concentration of the energy of the weak patterns -/

/-- The activation functions with the strengths `1 + (y - 1) s θ` of the weak functions. -/
private theorem isIntegrableActivation_rescaled_of_smul_eq (hf : IsIntegrableActivation ν f)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s)
    (hs : ∀ θ, |s θ| ≤ 1) (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] {b ε : ℝ} (hb : 0 < b)
    (hρ : ENNReal.ofReal b • ρ = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν') (y : ℝ) :
    IsIntegrableActivation ρ fun θ x => f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x) :=
  (isIntegrableActivation_add_of_smul_eq hf hu hB hν hν' hb hρ).add_const_mul
    (g := fun θ x => s θ * u θ x) ((hsm.comp measurable_fst).mul hu) (fun θ x =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans (hB θ x))) _

/-- The mean of the free energy after the subtraction of an affine function of `y`, on the scale
`N`. -/
private theorem tendsto_mean_sub_affine_div_natCast {F : ℝ × ℕ → ℝ} {c₀ c₁ y G : ℝ}
    (h : Tendsto (fun q : ℝ × ℕ => (q.1 ^ 2 / q.2 * F q - 0 - q.1 * (c₀ + (y - 1) * c₁)) / q.1 ^ 2)
      ((𝓝[≠] 0).curry atTop) (𝓝 G)) :
    Tendsto (fun q : ℝ × ℕ => (F q + q.2 * Real.log 2 -
        (q.2 * (Real.log 2 + (c₀ - c₁) / q.1) + y * (q.2 * (c₁ / q.1)))) / q.2)
      ((𝓝[≠] 0).curry atTop) (𝓝 G) := by
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  refine h.congr' ?_
  filter_upwards [(tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0),
    (tendsto_fst.mono_left hle).eventually eventually_mem_nhdsWithin] with q hq (hq1 : q.1 ≠ 0)
  have hq2 : (q.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  field_simp
  ring

/-- **The energy of many weak patterns is concentrated.** Let `ν` and `ν'` be finite measures on the
types. The patterns of density `ν` have the activation functions `f θ`, and the patterns of density
`ε⁻² ν'` have the weak activation functions `ε u θ`. The law of the type of a pattern is `ρ ε`, and
`M ε N / N` converges to the total density `β ε`. Let `s` be a weight with `|s| ≤ 1`, and let `W` be
the energy `∑ a, s (θ a) u (θ a) (·)`. Suppose that all minimizers `p` of the variational problem
with the term of the weak patterns have the same value `ℓ` of `∫ s θ ∫ K θ (p(r)) dr dν'`. Then
`𝔼⟨|W - 𝔼⟨W⟩|⟩ = o(N / |ε|)`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_integral_abs_sub_weak_add_smul_measure
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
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
    Tendsto (fun q : ℝ × ℕ => |q.1| * (∫ x, ∫ σ,
          |∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a) -
          ∫ x, ∫ σ, ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a)
            ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
            ∂(Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2])|
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2])) / q.2)
      ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  have hsu : Measurable (uncurry fun θ x => s θ * u θ x) := (hsm.comp measurable_fst).mul hu
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have h0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.1 ≠ 0 ∧ q.2 ≠ 0 :=
    ((tendsto_fst.mono_left hle).eventually eventually_mem_nhdsWithin).and
      ((tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0))
  have hI (ε : ℝ) (hε : ε ≠ 0) (y : ℝ) := isIntegrableActivation_rescaled_of_smul_eq hf hu hB hsm
    hs hν hν' (hβ ε hε) (hρ ε hε) y
  have hWm (q : ℝ × ℕ) (σ : Fin q.2 → ℤˣ) :
      Measurable fun x : Fin (M q.1 q.2) → Θ × (Fin q.2 → ℝ) =>
        ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a) := Finset.measurable_fun_sum _
    fun a _ => (measurable_typedEnergy hsu σ).comp (measurable_pi_apply a)
  have hXm (q : ℝ × ℕ) (σ : Fin q.2 → ℤˣ) :
      Measurable fun x : Fin (M q.1 q.2) → Θ × (Fin q.2 → ℝ) =>
        ∑ a, typedEnergy[q.2, fun θ x => f θ x + q.1 * u θ x] σ (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (measurable_typedEnergy
      (f := fun θ x => f θ x + q.1 * u θ x) (hf.measurable.add (hu.const_mul q.1)) σ).comp
        (measurable_pi_apply a)
  have key := tendsto_div_integral_integral_abs_sub_count_tilted_of_affine
    (l := (𝓝[≠] (0 : ℝ)).curry atTop)
    (P₀ := fun q : ℝ × ℕ => Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2])
    (X := fun q x σ => ∑ a, typedEnergy[q.2, fun θ x => f θ x + q.1 * u θ x] σ (x a) -
      q.1 * ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a))
    (b := fun q x σ => q.1 * ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a))
    (c := fun q => q.2 * (Real.log 2 + ((∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν') -
      ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν') / q.1))
    (d := fun q => q.2 * ((∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν') / q.1))
    (n := fun q => (q.2 : ℝ))
    (.of_forall fun q σ => ((hXm q σ).sub ((hWm q σ).const_mul _)).aemeasurable)
    (.of_forall fun q σ => (Integrable.of_bound (hWm q σ).aestronglyMeasurable
      (∑ _ : Fin (M q.1 q.2), B) (ae_of_all _ fun x => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => (abs_mul _ _).trans_le
          ((mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (hB _ _))))).const_mul _)
    (fun q y x => (log_sum_exp_weak_eq q.1 y x).symm)
    (h0.mono fun q hq y => ((hI q.1 hq.1 y).integrable_isingPatternFreeEnergy hq.2
      (M q.1 q.2)).add (integrable_const _))
    (tendsto_natCast_atTop_atTop.comp (tendsto_snd.mono_left hle)) (t := 1)
    (.of_forall fun y => (tendsto_mean_sub_affine_div_natCast
      (tendsto_rescaled_isingPatternFreeEnergy_add_smul_measure hf hu hB hsm hs hK hν hν' hβ hρ hM
        y)).congr' (h0.mono fun q hq => ?_))
    (.of_forall fun y => Tendsto.curry_nhds (G := fun _ => 0) (eventually_mem_nhdsWithin.mono
      fun ε hε => (hI ε hε y).tendsto_integral_abs_isingPatternFreeEnergy_add_sub_integral
        (hM ε hε) fun N => N * Real.log 2) tendsto_const_nhds)
    (hasDerivAt_isingParisiValue_overlapFunction hf hu hB hsm hs hK hℓ).differentiableAt
    fun _ => rfl
  · refine key.congr fun q => ?_
    simp only [one_mul, sub_add_cancel, integral_const_mul, ← mul_sub, abs_mul]
  · beta_reduce
    rw [integral_add ((hI q.1 hq.1 y).integrable_isingPatternFreeEnergy hq.2 (M q.1 q.2))
      (integrable_const _), integral_const, probReal_univ, one_smul]

/-! ### The Ghirlanda–Guerra identities -/

/-- The term of the weak patterns in the variational problem does not change if the weak functions
are centered. -/
private theorem centered_weak_term_eq (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {p : ℝ → ℝ}
    (hp : IsMonotonePath 1 p) :
    (∫ θ, ∫ x, (u θ x - ∫ y, u θ y ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 ∂ν') -
        ∫ θ, (∫ r in (0 : ℝ)..1, (K θ (p r) - (∫ y, u θ y ∂gaussianReal 0 1) ^ 2)) ∂ν' =
      (∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
        ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν' := by
  have h1 (θ : Θ) : ∫ x, (u θ x - ∫ y, u θ y ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 =
      ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 - (∫ y, u θ y ∂gaussianReal 0 1) ^ 2 := by
    have hL : MemLp (u θ) 2 (gaussianReal 0 1) :=
      .of_bound hu.of_uncurry_left.aestronglyMeasurable B (ae_of_all _ (hB θ))
    rw [← variance_eq_integral hL.aemeasurable, variance_eq_sub hL]
    rfl
  have hc : Integrable (fun θ => (∫ y, u θ y ∂gaussianReal 0 1) ^ 2) ν' :=
    .of_bound (hu.stronglyMeasurable.integral_prod_right'.measurable.pow_const
      2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun θ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (abs_integral_le_of_forall_abs_le _ (hB θ)) 2)
  simp only [h1]
  rw [integral_sub (integrable_integral_pow hu hB 2) hc,
    integral_integral_overlapFunction_sub_const hu hB hK hp hc, sub_sub_sub_cancel_right]

/-- Let `b ρ = ν + ε⁻² ν'`, where `ρ` is a probability measure. Then `ν' A ≤ b ε²` for every set
`A`, and for `|ε| ≤ 1` the probability `ρ A` has a lower bound that does not depend on `ε`. -/
private theorem le_mul_sq_and_div_le_measureReal {ρ : Measure Θ} [IsProbabilityMeasure ρ] {b ε : ℝ}
    (hb : 0 < b) (hε : ε ≠ 0) (hρ : ENNReal.ofReal b • ρ = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    (A : Set Θ) :
    ν'.real A ≤ b * ε ^ 2 ∧
      (|ε| ≤ 1 → ν'.real A / (ν.real univ + ν'.real univ) ≤ ρ.real A) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have h (A : Set Θ) : b * ε ^ 2 * ρ.real A = ν.real A * ε ^ 2 + ν'.real A := by
    rw [mul_right_comm, mul_measureReal_eq_of_smul_eq_add hb.le hρ A]
    field_simp
  have hA' : ν'.real A ≤ b * ε ^ 2 * ρ.real A :=
    (le_add_of_nonneg_left (by positivity)).trans_eq (h A).symm
  refine ⟨hA'.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one), fun h1 => ?_⟩
  have h2 : b * ε ^ 2 ≤ ν.real univ + ν'.real univ := by
    rw [← mul_one (b * ε ^ 2), ← probReal_univ (μ := ρ), h]
    exact add_le_add_left (mul_le_of_le_one_right measureReal_nonneg
      ((sq_le_one_iff_abs_le_one ε).2 h1)) _
  rw [div_le_iff₀ ((mul_pos hb hε2).trans_le h2), mul_comm]
  exact hA'.trans (mul_le_mul_of_nonneg_right h2 measureReal_nonneg)

variable [MeasurableSingletonClass Θ] {i : Θ}

/-- The energy of the centered weak patterns of the type `i` is concentrated on the scale `M |ε|`,
for `M + 1` patterns. -/
private theorem tendsto_integral_integral_abs_sub_centered_weak_singleton
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε)))
    (hi : ν'.real {i} ≠ 0) {ℓ : ℝ}
    (hℓ : ∀ p, IsMonotonePath 1 p → ((∫ θ, monotonePathRecursion (f θ) 1 p ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν') : ℝ) : EReal) + isingEntropy p =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) →
      ∫ r in (0 : ℝ)..1, K i (p r) = ℓ) :
    Tendsto (fun q : ℝ × ℕ => (∫ x, ∫ σ, |∑ a, typedEnergy[q.2, fun θ x =>
            ({i} : Set Θ).indicator 1 θ * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1)] σ (x a) -
          ∫ x, ∫ σ, ∑ a, typedEnergy[q.2, fun θ x =>
              ({i} : Set Θ).indicator 1 θ * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1)] σ (x a)
            ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1), x]
            ∂(Measure.pi fun _ : Fin (M q.1 q.2 + 1) => typedPatternLaw[ρ q.1, q.2])|
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (u θ x - ∫ y, u θ y ∂gaussianReal 0 1), x]
        ∂(Measure.pi fun _ : Fin (M q.1 q.2 + 1) => typedPatternLaw[ρ q.1, q.2])) /
          ((M q.1 q.2 + 1 : ℝ) * |q.1|)) ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  obtain ⟨hvm, hvB, -, hvK⟩ := centered_weak_properties hu hB
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have hM' (ε : ℝ) (hε : ε ≠ 0) :
      Tendsto (fun N : ℕ => ((M ε N + 1 : ℕ) : ℝ) / N) atTop (𝓝 (β ε)) := by
    simpa [add_div] using (hM ε hε).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hval : isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
      1 / 2 * ((∫ θ, ∫ x, (u θ x - ∫ y, u θ y ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 ∂ν') -
        ∫ θ, (∫ r in (0 : ℝ)..1, (K θ (stepPath k ζ q r) -
          (∫ y, u θ y ∂gaussianReal 0 1) ^ 2)) ∂ν')) =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) :=
    isingParisiValue_congr fun k ζ q hq hq1 => by
      rw [centered_weak_term_eq hu hB hK (hq.isMonotonePath hq1)]
  have h1 := tendsto_integral_integral_abs_sub_weak_add_smul_measure
    (s := ({i} : Set Θ).indicator 1)
    (u := fun θ x => u θ x - ∫ y, u θ y ∂gaussianReal 0 1)
    (K := fun θ r => K θ r - (∫ y, u θ y ∂gaussianReal 0 1) ^ 2) (M := fun ε N => M ε N + 1)
    (ℓ := ν'.real {i} * (ℓ - (∫ y, u i y ∂gaussianReal 0 1) ^ 2)) hf hvm hvB
    (measurable_one.indicator (measurableSet_singleton i)) (abs_indicator_one_le_one _)
    (fun θ r hr => by rw [hvK θ r hr, hK θ r hr]) (hν.mono fun θ h => by funext x; simp [h]) hν' hβ
    hρ hM' fun p hp hpP => by
      rw [hval, centered_weak_term_eq hu hB hK hp] at hpP
      rw [integral_indicator_singleton_mul,
        integral_overlapFunction_sub_const hu.of_uncurry_left (hB i) (hK i) hp, hℓ p hp hpP]
  have hr := (tendsto_div_and_tendsto_one_sub_div hβ hM').1
  have hi' : 0 < ν'.real {i} := measureReal_nonneg.lt_of_ne' hi
  have h2 := ((h1.mul hr).norm).const_mul (ν'.real {i})⁻¹
  rw [zero_mul, norm_zero, mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [(tendsto_fst.mono_left hle).eventually eventually_mem_nhdsWithin,
    (tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)] with q (hq : q.1 ≠ 0) hq2
  have hN : (q.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq2
  have hb := hβ q.1 hq
  have h3 := (le_mul_sq_and_div_le_measureReal hb hq (hρ q.1 hq) {i}).1
  have key (I m : ℝ) (hm : m ≠ 0) : I / (m * |q.1|) =
      (β q.1 * q.1 ^ 2)⁻¹ * (|q.1| * I / q.2 * (β q.1 / (m / q.2))) := by
    have h4 := abs_ne_zero.2 hq
    rw [← sq_abs q.1]
    field_simp
  push_cast
  rw [key _ _ (by positivity), norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hi' h3) (norm_nonneg _)

/-- **The Ghirlanda–Guerra identities with many weak patterns.** Let `ν`, `ν'`, `ρ`, `β` and `M` be
as in `tendsto_integral_integral_abs_sub_weak_add_smul_measure`: there are `N / ε²` patterns with
the weak functions `ε u θ`. Let `i` be a type with `ν' {i} > 0`, and suppose that all minimizers `p`
of the variational problem with the term of the weak patterns have the same value of
`∫ K i (p(r)) dr`. Let the continuous function `ψ` satisfy `ψ (r ^ d) = K i r`. Then the identities
for `ψ` and all monomials of the powers `R ^ d` of the overlaps of `n` replicas hold in the limit,
first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_ghirlandaGuerra_defect_overlapArray_add_smul_measure
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε)))
    (hi : ν'.real {i} ≠ 0) {ℓ : ℝ}
    (hℓ : ∀ p, IsMonotonePath 1 p → ((∫ θ, monotonePathRecursion (f θ) 1 p ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν') : ℝ) : EReal) + isingEntropy p =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) →
      ∫ r in (0 : ℝ)..1, K i (p r) = ℓ) {d : ℕ} {ψ : C(Icc (-1 : ℝ) 1, ℝ)}
    (hψ : ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K i r) {Λ : ℝ × ℕ → Measure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, Λ q = ((Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l'] ^ d)
    (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) :
    Tendsto (fun q => (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j n] ∂(Λ q) -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(Λ q)) * (∫ R, entry[ψ, R 0 1] ∂(Λ q)) +
          ∑ k ∈ Finset.univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j k] ∂(Λ q)))
      ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have hi' : 0 < ν'.real {i} := measureReal_nonneg.lt_of_ne' hi
  have hfi : f i = 0 := by
    by_contra h
    have h1 : ν' {i} = 0 := measure_mono_null (by simpa using h) (ae_iff.1 hν')
    exact hi (by rw [measureReal_def, h1, ENNReal.toReal_zero])
  have hMt : Tendsto (fun q : ℝ × ℕ => M q.1 q.2) ((𝓝[≠] 0).curry atTop) atTop :=
    tendsto_atTop.2 fun b => eventually_curry_iff.2 (eventually_mem_nhdsWithin.mono fun ε hε =>
      (tendsto_id.atTop_of_tendsto_natCast_div (hβ ε hε) (hM ε hε)).eventually_ge_atTop b)
  have hpos : 0 < ν'.real {i} / (ν.real univ + ν'.real univ) :=
    div_pos hi' (add_pos_of_nonneg_of_pos measureReal_nonneg
      (hi'.trans_le (measureReal_mono (subset_univ _))))
  have hlow : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop,
      ν'.real {i} / (ν.real univ + ν'.real univ) ≤ (ρ q.1).real {i} := by
    refine (tendsto_fst.mono_left hle).eventually
      (p := fun ε => ν'.real {i} / _ ≤ (ρ ε).real {i}) ?_
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with ε (hε : ε ≠ 0) h1
    exact (le_mul_sq_and_div_le_measureReal (hβ ε hε) hε (hρ ε hε) {i}).2 (by simpa using h1)
  have hc := tendsto_integral_integral_abs_sub_centered_weak_singleton hf hu hB hK hν hν' hβ hρ hM
    hi hℓ
  exact tendsto_ghirlandaGuerra_defect_overlapArray_of_tendsto_weak_energy
    (ν := fun q : ℝ × ℕ => ρ q.1) (ε := fun q => q.1) (N := fun q => q.2)
    (M := fun q => M q.1 q.2) hf.measurable hu hB (hK i)
    (tendsto_fst.mono_left hle) ((tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0))
    hMt hpos hlow hfi hψ hc hΛ n j m

/-! ### The convergence of the law of the array -/

/-- **The law of all overlaps with many weak patterns.** Let `ν`, `ν'`, `ρ`, `β` and `M` be as in
`tendsto_integral_integral_abs_sub_weak_add_smul_measure`: there are `N / ε²` patterns with the weak
functions `ε u θ`. Suppose that every minimizer of the variational problem with the term of the weak
patterns is equal to `p₀` almost everywhere. Let `d` be an exponent, and suppose that the constant
`1` and the continuous functions `ψ` with `ψ (r ^ d) = K θ r` for a type `θ` with `ν' {θ} > 0` have
a dense span in `C([-1, 1], ℝ)`. Let `Γ` be the law of a Gram array with the Ghirlanda–Guerra
identities such that one entry has the law of `p₀ ^ d`; there is exactly one such law. Then the law
of the powers `R(σˡ, σˡ') ^ d` of the overlaps of infinitely many replicas converges to `Γ`, first
for `N → ∞` and then for `ε → 0`. In particular, the limit is ultrametric. -/
theorem tendsto_overlapArray_pow_add_smul_measure_of_dense_span
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {d : ℕ}
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν'.real {θ} ≠ 0 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K θ r}) :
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
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure)
    (hq : IsQuantilePath Γ.toMeasure fun s => p₀ s ^ d)
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.1 q.2) =>
      typedPatternLaw[ρ q.1, q.2]).bind fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l'] ^ d) :
    Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  have hmin (θ : Θ) (p : ℝ → ℝ) (h : p =ᵐ[volume.restrict (Ioo 0 1)] p₀) :
      ∫ r in (0 : ℝ)..1, K θ (p r) = ∫ r in (0 : ℝ)..1, K θ (p₀ r) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (h.mono fun r hr => congrArg (K θ) hr)
  refine tendsto_overlapArray_pow_of_dense_span
    (F := fun (q : ℝ × ℕ) θ x => f θ x + q.1 * u θ x)
    (fun q => hf.measurable.add (hu.const_mul q.1)) ((tendsto_snd.mono_left
      curry_le_prod).eventually (eventually_ne_atTop 0)) hd hΓ hq hΛ ?_ ?_
  · rintro ψ ⟨θ, hθ, hψ⟩
    have e : ∫ r in (0 : ℝ)..1, entry[ψ, p₀ r ^ d] = ∫ r in (0 : ℝ)..1, K θ (p₀ r) :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun r hr =>
        hψ _ (Icc_subset_Icc_left (by norm_num) (hp₀.mem_Icc r hr))
    have h := (tendsto_integral_overlap_add_smul_measure (s := ({θ} : Set Θ).indicator 1)
      (ℓ := ν'.real {θ} * ∫ r in (0 : ℝ)..1, K θ (p₀ r)) hf hu hB
      (measurable_one.indicator (measurableSet_singleton θ)) (abs_indicator_one_le_one _) hK hν hν'
      hβ hρ hM fun p hp hpP => by
        rw [integral_indicator_singleton_mul, hmin θ p (huniq p hp hpP)]).const_mul (ν'.real {θ})⁻¹
    simp only [integral_indicator_singleton_mul _ _ fun θ' => K θ' _, integral_const_mul,
      inv_mul_cancel_left₀ hθ] at h
    rw [e]
    simpa only [hψ _ (overlap_mem_Icc _ _)] using h
  · rintro n j m ψ ⟨θ, hθ, hψ⟩
    exact tendsto_ghirlandaGuerra_defect_overlapArray_add_smul_measure hf hu hB hK hν hν' hβ hρ hM
      hθ (fun p hp hpP => hmin θ p (huniq p hp hpP)) hψ hΛ n j m

/-- **The law of all overlaps with many weak patterns, for convex activation functions.** Let almost
every activation function `f θ` be convex and Lipschitz, with square integrable Lipschitz constants.
Let the overlap functions `K θ` have the dense span of
`tendsto_overlapArray_pow_add_smul_measure_of_dense_span` for the exponent `d`, and let
`r ↦ ∫ K θ r dν'` be Lipschitz on `[0, 1]`. Then the variational problem with the term of the weak
patterns has a minimizer `p₀`, and the law of the array of the powers `R(σˡ, σˡ') ^ d` converges to
the law `Γ` with the Ghirlanda–Guerra identities and the quantile path `p₀ ^ d`. There is no
hypothesis on the minimizer. -/
theorem exists_tendsto_overlapArray_pow_add_smul_measure_of_convexOn
    (hf : IsIntegrableActivation ν f) {L : Θ → ℝ≥0}
    (hL : Integrable (fun θ => (L θ : ℝ) ^ 2) ν) (hfL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ))
    (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ)) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {C : ℝ≥0} (hξ : LipschitzOnWith C (fun r => ∫ θ, K θ r ∂ν') (Icc 0 1)) {d : ℕ}
    (hd : Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) |
      ∃ θ, ν'.real {θ} ≠ 0 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ d] = K θ r}) :
        Set C(Icc (-1 : ℝ) 1, ℝ)))
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε)))
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.1 q.2) =>
      typedPatternLaw[ρ q.1, q.2]).bind fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l'] ^ d) :
    ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)), IsMonotonePath 1 p₀ ∧
      ((∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν') : ℝ) : EReal) + isingEntropy p₀ =
      isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ r in (0 : ℝ)..1, K θ (stepPath k ζ q r)) ∂ν')) ∧
      IsQuantilePath Γ.toMeasure (fun s => p₀ s ^ d) ∧ IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  obtain ⟨p₀, hp₀, h⟩ := hf.exists_forall_add_overlapFunction_add_isingEntropy_eq_iff hL hfL hconv
    hu hB hK hξ (∫ θ, ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν')
  obtain ⟨Γ, hΓ, hq⟩ := IsMonotonePath.exists_isGhirlandaGuerraOverlapLaw
    (one_pow (M := ℝ) d ▸ hp₀.pow d)
  exact ⟨p₀, Γ, hp₀, (h p₀ hp₀).2 .rfl, hq, hΓ,
    tendsto_overlapArray_pow_add_smul_measure_of_dense_span hf hu hB hK hd hν hν' hβ hρ hM hp₀
      (fun p hp hpP => (h p hp).1 hpP) hΓ hq hΛ⟩

end SpinGlasses
