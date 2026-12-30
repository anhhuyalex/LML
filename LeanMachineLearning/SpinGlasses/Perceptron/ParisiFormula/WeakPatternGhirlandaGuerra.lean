/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IndicatorConst
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Probability.Gibbs.WeakIndependentEnergy
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConcentrationAtDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternSelection

/-!
# The Ghirlanda–Guerra identities for the perceptron with weak patterns

The patterns of the Ising perceptron have types `θ` with activation functions `f θ + ε u θ`, where
`u` is bounded and `f θ = 0` or `u θ = 0` for every `θ`. The limits are taken first for `N → ∞` and
then for `ε → 0`.

Suppose that all minimizers of the variational problem for `f` give the same value to the
second-order term of the free energy in `ε`. Then the energy of the weak patterns is concentrated:
its fluctuations are of smaller order than `N |ε|`. This follows from the differentiability of the
second-order term in the strengths of the weak patterns. Let the weak patterns of the type `i` have
positive probability, and let `u i` have Gaussian mean zero. Then the overlaps satisfy the
Ghirlanda–Guerra identities for the overlap function `K i` of `u i` in the limit, by
`WeakIndependentEnergy.lean`. So the weak patterns act as the Gaussian perturbation in the
usual proof of these identities, and no average over the strength `ε` is needed.

## Main results

* `SpinGlasses.tendsto_integral_integral_abs_sub_weak`: the energy of the weak patterns is
  concentrated on the scale `N |ε|`.
* `SpinGlasses.tendsto_ghirlandaGuerra_defect_weak_patterns_of_integral_eq_zero`: the identities for
  the overlap function of the weak patterns of one type.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2 and 3.7, for the
  identities from a Gaussian perturbation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f u K : Θ → ℝ → ℝ} {s : Θ → ℝ} {B α : ℝ}

/-- The activation functions with the strengths `1 + (y - 1) s θ` of the weak functions. -/
private theorem isIntegrableActivation_rescaled (hf : IsIntegrableActivation ν f)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s)
    (hs : ∀ θ, |s θ| ≤ 1) (ε y : ℝ) :
    IsIntegrableActivation ν fun θ x => f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x) :=
  (hf.add_const_mul hu hB ε).add_const_mul (g := fun θ x => s θ * u θ x)
    ((hsm.comp measurable_fst).mul hu) (fun θ x => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans (hB θ x))) _

/-- `N ε² → ∞`, first for `N → ∞` and then for `ε → 0`. -/
private theorem tendsto_mul_sq_curry_atTop :
    Tendsto (fun q : ℝ × ℕ => (q.2 : ℝ) * q.1 ^ 2) ((𝓝[≠] 0).curry atTop) atTop := by
  refine tendsto_atTop.2 fun b => eventually_curry_iff.2 ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero hε)).eventually_ge_atTop b

/-- The fluctuations of the free energy are of smaller order than `N ε²`, since they are of the
order `o(N)` for fixed `ε`. A constant `C` can be added. -/
private theorem tendsto_fluctuation (hf : IsIntegrableActivation ν f)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s)
    (hs : ∀ θ, |s θ| ≤ 1) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (y : ℝ) (C : ℝ × ℕ → ℝ) :
    Tendsto (fun q : ℝ × ℕ => (∫ x, |(isingPatternFreeEnergy typedEnergy[q.2, fun θ x =>
          f θ x + q.1 * u θ x + q.1 * (y - 1) * (s θ * u θ x)] x + C q) -
        ∫ x, (isingPatternFreeEnergy typedEnergy[q.2, fun θ x =>
          f θ x + q.1 * u θ x + q.1 * (y - 1) * (s θ * u θ x)] x + C q)
            ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])|
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) / (q.2 * q.1 ^ 2))
      ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  simp only [← div_div]
  refine Tendsto.curry_nhds (F := fun ε N => (∫ x, |(isingPatternFreeEnergy typedEnergy[N,
          fun θ x => f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)] x + C (ε, N)) -
        ∫ x, (isingPatternFreeEnergy typedEnergy[N, fun θ x =>
          f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)] x + C (ε, N))
            ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) / N / ε ^ 2)
    (G := fun _ => 0) (.of_forall fun ε => ?_) tendsto_const_nhds
  simpa only [zero_div] using ((isIntegrableActivation_rescaled hf hu hB hsm hs ε y
    ).tendsto_integral_abs_isingPatternFreeEnergy_add_sub_integral hM fun N => C (ε, N)).div_const
      (ε ^ 2)

omit [MeasurableSpace Θ] in
/-- The energy with the strengths `1 + (y - 1) s θ` is affine in `y`. -/
theorem log_sum_exp_weak_eq {N m : ℕ} (ε y : ℝ) (x : Fin m → Θ × (Fin N → ℝ)) :
    Real.log (∑ σ, Real.exp (∑ a, typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ (x a) -
        ε * ∑ a, typedEnergy[N, fun θ x => s θ * u θ x] σ (x a) +
          y * (ε * ∑ a, typedEnergy[N, fun θ x => s θ * u θ x] σ (x a)))) =
      isingPatternFreeEnergy typedEnergy[N, fun θ x =>
        f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)] x + N * Real.log 2 := by
  have e (σ : Fin N → ℤˣ) : ∑ a, typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ (x a) -
      ε * ∑ a, typedEnergy[N, fun θ x => s θ * u θ x] σ (x a) +
        y * (ε * ∑ a, typedEnergy[N, fun θ x => s θ * u θ x] σ (x a)) =
      ∑ a, typedEnergy[N, fun θ x => f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)] σ (x a) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have h0 : 0 < ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, typedEnergy[N, fun θ x =>
      f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)] σ (x a)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [e, isingPatternFreeEnergy_def]
  rw [Real.log_mul (by positivity) h0.ne', Real.log_inv, Real.log_pow]
  ring

/-- The mean of the free energy after the subtraction of an affine function of `y`, on the scale
`N ε²`. -/
private theorem tendsto_mean_sub_affine_div
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1) {M : ℕ → ℕ} {y V c d L : ℝ}
    (h : Tendsto (fun q : ℝ × ℕ => ((q.2 : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[q.2,
          fun θ x => f θ x + q.1 * u θ x + q.1 * (y - 1) * (s θ * u θ x)] x
            ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]) -
        V - q.1 * (c + (y - 1) * d)) / q.1 ^ 2) ((𝓝[≠] 0).curry atTop) (𝓝 L)) :
    Tendsto (fun q : ℝ × ℕ => (∫ x, (isingPatternFreeEnergy typedEnergy[q.2, fun θ x =>
          f θ x + q.1 * u θ x + q.1 * (y - 1) * (s θ * u θ x)] x + q.2 * Real.log 2)
            ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]) -
        (q.2 * (Real.log 2 + V + q.1 * (c - d)) + y * (q.2 * (q.1 * d)))) / (q.2 * q.1 ^ 2))
      ((𝓝[≠] 0).curry atTop) (𝓝 L) := by
  refine h.congr' ?_
  filter_upwards [(tendsto_snd.mono_left curry_le_prod).eventually (eventually_ne_atTop 0)]
    with q hq
  have hq2 : (q.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [integral_add ((isIntegrableActivation_rescaled hf hu hB hsm hs q.1 y
    ).integrable_isingPatternFreeEnergy hq (M q.2)) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  have h (I : ℝ) : ((q.2 : ℝ)⁻¹ * I - V - q.1 * (c + (y - 1) * d)) / q.1 ^ 2 =
      (I + q.2 * Real.log 2 - (q.2 * (Real.log 2 + V + q.1 * (c - d)) + y * (q.2 * (q.1 * d)))) /
        (q.2 * q.1 ^ 2) := by
    rw [← mul_div_mul_left _ _ hq2]
    congr 1
    linear_combination mul_inv_cancel_left₀ hq2 I
  exact h _

/-- **The energy of the weak patterns is concentrated.** Among the minimizers of the variational
problem for `f`, let `p₀` have the largest mean of `∫ K θ (p(r)) dr`. Suppose that every other
minimizer with this mean has the same mean of `s θ ∫ K θ (p(r)) dr` as `p₀`. This is true for the
minimizer that the weak patterns select (`IsSelectedMinimizer`). Let `W = ∑ a, s (θ a) u (θ a) (·)`
be the energy of the weak patterns with the weights `|s| ≤ 1`. Then `𝔼⟨|W - 𝔼⟨W⟩|⟩ = o(N |ε|)` for
the activation functions `f + ε u`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_integral_abs_sub_weak
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s)
    (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {p₀ : ℝ → ℝ}
    (hp₀ : IsMonotonePath 1 p₀)
    (hmin : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
      randomPerceptronParisiValue ν f α)
    (hmax : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α →
      ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν ≤ ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α →
      ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν = ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν →
        ∫ θ, s θ * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν =
          ∫ θ, s θ * (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν) :
    Tendsto (fun q : ℝ × ℕ => (∫ x, ∫ σ, |∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a) -
          ∫ x, ∫ σ, ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a)
            ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
            ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])|
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) / (q.2 * |q.1|))
      ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  have hsu : Measurable (uncurry fun θ x => s θ * u θ x) := (hsm.comp measurable_fst).mul hu
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have hN0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.2 ≠ 0 :=
    (tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)
  have hε0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.1 ≠ 0 :=
    (tendsto_fst.mono_left hle).eventually eventually_mem_nhdsWithin
  -- the second-order term of the free energy is a differentiable function of `y`
  obtain ⟨g, hg, hg'⟩ := exists_tendsto_randomPerceptronParisiValue_rescaled_and_hasDerivAt hf hfu
    hu hB hsm hs hK hα hp₀ hmin hmax huniq
  have hWm (q : ℝ × ℕ) (σ : Fin q.2 → ℤˣ) : Measurable fun x : Fin (M q.2) → Θ × (Fin q.2 → ℝ) =>
      ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a) := Finset.measurable_fun_sum _
    fun a _ => (measurable_typedEnergy hsu σ).comp (measurable_pi_apply a)
  have hXm (q : ℝ × ℕ) (σ : Fin q.2 → ℤˣ) : Measurable fun x : Fin (M q.2) → Θ × (Fin q.2 → ℝ) =>
      ∑ a, typedEnergy[q.2, fun θ x => f θ x + q.1 * u θ x] σ (x a) := Finset.measurable_fun_sum _
    fun a _ => (measurable_typedEnergy (hf.add_const_mul hu hB q.1).measurable σ).comp
      (measurable_pi_apply a)
  have key := tendsto_div_integral_integral_abs_sub_count_tilted_of_affine
    (l := (𝓝[≠] (0 : ℝ)).curry atTop)
    (P₀ := fun q : ℝ × ℕ => Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])
    (X := fun q x σ => ∑ a, typedEnergy[q.2, fun θ x => f θ x + q.1 * u θ x] σ (x a) -
      q.1 * ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a))
    (b := fun q x σ => q.1 * ∑ a, typedEnergy[q.2, fun θ x => s θ * u θ x] σ (x a))
    (c := fun q => q.2 * (Real.log 2 + randomPerceptronParisiValue ν f α +
      q.1 * (α * (∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν) -
        α * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν)))
    (d := fun q => q.2 * (q.1 * (α * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν)))
    (.of_forall fun q σ => ((hXm q σ).sub ((hWm q σ).const_mul _)).aemeasurable)
    (.of_forall fun q σ => (Integrable.of_bound (hWm q σ).aestronglyMeasurable
      (∑ _ : Fin (M q.2), B) (ae_of_all _ fun x => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => (abs_mul _ _).trans_le
          ((mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (hB _ _))))).const_mul _)
    (fun q y x => (log_sum_exp_weak_eq q.1 y x).symm)
    (hN0.mono fun q hq y => ((isIntegrableActivation_rescaled hf hu hB hsm hs q.1 y
      ).integrable_isingPatternFreeEnergy hq (M q.2)).add (integrable_const _))
    tendsto_mul_sq_curry_atTop (t := 1) (eventually_mem_nhds_iff.2 (Ioo_mem_nhds zero_lt_one
      one_lt_two) |>.mono fun y hy => tendsto_mean_sub_affine_div hf hu hB hsm hs
        (tendsto_rescaled_isingPatternFreeEnergy hf hu hB hsm hs hM (hg y (mem_of_mem_nhds hy))))
    (.of_forall fun y => tendsto_fluctuation hf hu hB hsm hs hM y fun q => q.2 * Real.log 2)
    hg'.differentiableAt fun _ => rfl
  refine key.congr' (hε0.mono fun q hq => ?_)
  simp only [one_mul, sub_add_cancel, integral_const_mul, ← mul_sub, abs_mul]
  rw [← sq_abs q.1]
  have h1 : |q.1| ≠ 0 := abs_ne_zero.2 hq
  field_simp

variable [MeasurableSingletonClass Θ] {M : ℕ → ℕ} {p₀ : ℝ → ℝ} {i : Θ}

/-- The means and the covariances of the weak energy of one pattern, for the patterns of the type
`i`. -/
private theorem integral_weak_typedEnergy_moments {N : ℕ} (hN : N ≠ 0) (hu : Measurable (u i))
    (hum : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u i z.1 * u i (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K i r) (σ τ : Fin N → ℤˣ) :
    ∫ y, typedEnergy[N, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x] σ y ∂typedPatternLaw[ν, N] =
      ν.real {i} * ∫ x, u i x ∂gaussianReal 0 1 ∧
    ∫ y, typedEnergy[N, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x] σ y *
        typedEnergy[N, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x] τ y ∂typedPatternLaw[ν, N] =
      ν.real {i} * K i overlap[N, σ, τ] := by
  have hsm : Measurable (({i} : Set Θ).indicator (1 : Θ → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton i)
  have hsu : Measurable (uncurry fun θ x => ({i} : Set Θ).indicator (1 : Θ → ℝ) θ * u θ x) :=
    (hsm.comp measurable_fst).mul hum
  have hb (y : Θ × (Fin N → ℝ)) (σ : Fin N → ℤˣ) :
      |typedEnergy[N, fun θ x => ({i} : Set Θ).indicator (1 : Θ → ℝ) θ * u θ x] σ y| ≤ B := by
    exact (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _)
      (abs_indicator_one_le_one _ _)).trans (hB _ _))
  have hm := measurable_typedEnergy hsu (N := N)
  obtain ⟨h1, -, h2⟩ := integral_comp_field_moments hu hK (isGaussianProcess_patternField N)
    (fun σ => by
      rw [integral_comp_patternField hN (F := fun y => y) (by fun_prop), integral_id_gaussianReal])
    integral_patternField_mul_patternField
    (fun σ => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) σ) σ τ
  constructor
  · rw [integral_prod _ (.of_bound (hm σ).aestronglyMeasurable B (ae_of_all _ fun y => hb y σ))]
    simp only [integral_const_mul]
    rw [integral_indicator_singleton_mul, h1]
  · have hi2 : Integrable (fun y => typedEnergy[N, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x]
        σ y * typedEnergy[N, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x] τ y)
          typedPatternLaw[ν, N] :=
      .of_bound ((hm σ).mul (hm τ)).aestronglyMeasurable (B * B) (ae_of_all _ fun y =>
        abs_mul_le_mul_of_abs_le (hb y σ) (hb y τ))
    rw [integral_prod _ hi2]
    have e (θ : Θ) : ∫ y : Fin N → ℝ, ({i} : Set Θ).indicator 1 θ * u θ patternField[N, σ, y] *
        (({i} : Set Θ).indicator 1 θ * u θ patternField[N, τ, y])
          ∂(Measure.pi fun _ => gaussianReal 0 1) = ({i} : Set Θ).indicator 1 θ *
        ∫ y : Fin N → ℝ, u θ patternField[N, σ, y] * u θ patternField[N, τ, y]
          ∂(Measure.pi fun _ => gaussianReal 0 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hθ : θ ∈ ({i} : Set Θ) <;> simp [hθ]
    simp only [e]
    rw [integral_indicator_singleton_mul, h2]

/-- The energy of the weak patterns of the type `i` is concentrated on the scale `M |ε|`, for `M +
1` patterns. -/
theorem tendsto_integral_integral_abs_sub_weak_singleton
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hp₀ : IsSelectedMinimizer ν f K α p₀) :
    Tendsto (fun q : ℝ × ℕ => (∫ x, ∫ σ, |∑ a, typedEnergy[q.2, fun θ x =>
            ({i} : Set Θ).indicator 1 θ * u θ x] σ (x a) -
          ∫ x, ∫ σ, ∑ a, typedEnergy[q.2, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x] σ (x a)
            ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
            ∂(Measure.pi fun _ : Fin (M q.2 + 1) => typedPatternLaw[ν, q.2])|
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2 + 1) => typedPatternLaw[ν, q.2])) /
          ((M q.2 + 1 : ℝ) * |q.1|)) ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have hM' : Tendsto (fun N : ℕ => ((M N + 1 : ℕ) : ℝ) / N) atTop (𝓝 α) := by
    simpa [add_div] using hM.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 := tendsto_integral_integral_abs_sub_weak (ν := ν) (s := ({i} : Set Θ).indicator 1) hf hfu
    hu hB (measurable_one.indicator (measurableSet_singleton i)) (abs_indicator_one_le_one _) hK
    hα hM' hp₀.isMonotonePath hp₀.add_isingEntropy_eq hp₀.integral_le fun p hp hpP e =>
      integral_congr_ae ((hp₀.ae_eq p hp hpP e).mono fun θ hθ => congrArg _ hθ)
  have h2 := h1.mul ((hM'.inv₀ hα.ne').comp (tendsto_snd.mono_left hle))
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)] with q hq
  have hq2 : (q.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  simp only [Function.comp_apply, inv_div]
  push_cast
  field_simp

/-- **The Ghirlanda–Guerra identities from the concentration of the weak energy.** For every `q`
let the types of the patterns have the law `ν q`, and let there be `M q → ∞` patterns in the
dimension `N q`, with the activation functions `f + ε q u`. Let the type `i` have at least the
probability `p > 0` for the laws `ν q`, let `f i = 0`, and let `u i` have Gaussian mean zero, with
the overlap function `K i`. Suppose that `ε q → 0` and that the energy of the patterns of the type
`i` fluctuates by less than the order `M |ε|`. For a function `Φ` of the replicas `r ∈ R` with
`|Φ| ≤ 1`, a replica `r₀ ∈ R` and one more replica `none`,

`𝔼⟨Φ (∑ r ≠ r₀, K i (R(r₀, r)) - |R| K i (R(r₀, none)))⟩ + 𝔼⟨Φ⟩ 𝔼⟨K i (R₁₂)⟩ → 0`. -/
theorem tendsto_ghirlandaGuerra_defect_of_tendsto_weak_energy {ι : Type*} {l : Filter ι}
    {ν : ι → Measure Θ} [∀ q, IsProbabilityMeasure (ν q)] {ε : ι → ℝ} {N M : ι → ℕ} {p : ℝ}
    (hf : Measurable (uncurry f)) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u i z.1 * u i (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K i r) (hε : Tendsto ε l (𝓝[≠] 0))
    (hN : ∀ᶠ q in l, N q ≠ 0) (hM : Tendsto M l atTop) (hp : 0 < p)
    (hi : ∀ᶠ q in l, p ≤ (ν q).real {i}) (hfi : f i = 0) (h0 : ∫ x, u i x ∂gaussianReal 0 1 = 0)
    (hc : Tendsto (fun q => (∫ x, ∫ σ, |∑ a, typedEnergy[N q, fun θ x =>
            ({i} : Set Θ).indicator 1 θ * u θ x] σ (x a) -
          ∫ x, ∫ σ, ∑ a, typedEnergy[N q, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x] σ (x a)
            ∂typedGibbs[N q, fun θ x => f θ x + ε q * u θ x, x]
            ∂(Measure.pi fun _ : Fin (M q + 1) => typedPatternLaw[ν q, N q])|
        ∂typedGibbs[N q, fun θ x => f θ x + ε q * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q + 1) => typedPatternLaw[ν q, N q])) /
          ((M q + 1 : ℝ) * |ε q|)) l (𝓝 0))
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R) {Φ : ∀ q, (R → Fin (N q) → ℤˣ) → ℝ}
    (hΦ : ∀ q σ, |Φ q σ| ≤ 1) :
    Tendsto (fun q => ∫ x, ∫ τ, Φ q (fun r => τ (some r)) *
        (∑ r ∈ Finset.univ.erase r₀, K i overlap[N q, τ (some r₀), τ (some r)] -
          Fintype.card R * K i overlap[N q, τ (some r₀), τ none])
          ∂(Measure.pi fun _ : Option R => typedGibbs[N q, fun θ x => f θ x + ε q * u θ x, x])
          ∂(Measure.pi fun _ : Fin (M q) => typedPatternLaw[ν q, N q]) +
      (∫ x, ∫ τ, Φ q τ ∂(Measure.pi fun _ : R => typedGibbs[N q, fun θ x => f θ x + ε q * u θ x, x])
        ∂(Measure.pi fun _ : Fin (M q) => typedPatternLaw[ν q, N q])) *
        ∫ x, ∫ τ, K i overlap[N q, τ 0, τ 1]
          ∂(Measure.pi fun _ : Fin 2 => typedGibbs[N q, fun θ x => f θ x + ε q * u θ x, x])
          ∂(Measure.pi fun _ : Fin (M q) => typedPatternLaw[ν q, N q])) l (𝓝 0) := by
  have key := tendsto_ghirlandaGuerra_defect_weak (l := l) (μ := fun q => typedPatternLaw[ν q, N q])
    (U := fun q => typedEnergy[N q, fun θ x => f θ x + ε q * u θ x])
    (w := fun q => typedEnergy[N q, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x])
    (A := fun q => {y | y.1 = i}) (ε := ε)
    (κ := fun q σ τ => (ν q).real {i} * K i overlap[N q, σ, τ])
    (κ₀ := fun q => (ν q).real {i} * K i 1) (Φ := Φ) (M := M)
    (c := fun q => ∫ x, ∫ σ, ∑ a, typedEnergy[N q, fun θ x =>
      ({i} : Set Θ).indicator 1 θ * u θ x] σ (x a)
            ∂typedGibbs[N q, fun θ x => f θ x + ε q * u θ x, x]
            ∂(Measure.pi fun _ : Fin (M q + 1) => typedPatternLaw[ν q, N q]))
    (B := B) (p := p) (fun q => measurable_typedEnergy (f := fun θ x => f θ x + ε q * u θ x)
      (hf.add (hu.const_mul (ε q))))
    (fun q => measurable_typedEnergy (f := fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x)
      (((measurable_one.indicator (measurableSet_singleton i)).comp measurable_fst).mul hu))
    (fun q σ y => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_indicator_one_le_one _ _)).trans (hB _ _)))
    (fun q => measurable_fst (measurableSet_singleton i)) hp (hi.mono fun q hq => ?_)
    (fun q y hy σ => ?_) (fun q y hy σ => ?_) (hN.mono fun q hq => ⟨fun σ => ?_, fun σ τ => ?_,
      fun σ => ?_⟩) hΦ r₀ hε hM hc
  · -- the factor `(ν q).real {i}` is at least `p`
    have h3 := key.norm.const_mul p⁻¹
    rw [norm_zero, mul_zero] at h3
    refine squeeze_zero_norm' (hi.mono fun q hq => ?_) h3
    have hq0 : 0 < (ν q).real {i} := hp.trans_le hq
    have e1 (φ a b : ℝ) : φ * ((ν q).real {i} * a - Fintype.card R * ((ν q).real {i} * b)) =
        (ν q).real {i} * (φ * (a - Fintype.card R * b)) := by ring
    simp only [← Finset.mul_sum, e1, integral_const_mul]
    rw [mul_left_comm _ ((ν q).real {i}), ← mul_add, norm_mul, Real.norm_of_nonneg hq0.le]
    exact (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv_mul₀ hp).2 hq)).trans_eq
      (mul_assoc _ _ _)
  · have e : {y : Θ × (Fin (N q) → ℝ) | y.1 = i} = ({i} : Set Θ) ×ˢ Set.univ := by ext; simp
    rwa [e, measureReal_prod_prod, probReal_univ, mul_one]
  · have hy' : y.1 = i := hy
    simp [hy', hfi]
  · have hy' : y.1 ≠ i := hy
    simp [hy']
  · exact (integral_weak_typedEnergy_moments (ν := ν q) hq hu.of_uncurry_left hu hB hK σ σ
      ).1.trans (by rw [h0, mul_zero])
  · exact (integral_weak_typedEnergy_moments (ν := ν q) hq hu.of_uncurry_left hu hB hK σ τ).2
  · rw [inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hq) σ]

/-- **The Ghirlanda–Guerra identities from weak patterns.** Let `p₀` be the minimizer of the
variational problem for `f` that the weak patterns select. Let the type `i` have positive
probability, let `f i = 0`, and let `u i` have Gaussian mean zero, with the overlap function `K i`.
For a function `Φ` of the replicas `r ∈ R` with `|Φ| ≤ 1`, a replica `r₀ ∈ R` and one more replica
`none`,

`𝔼⟨Φ (∑ r ≠ r₀, K i (R(r₀, r)) - |R| K i (R(r₀, none)))⟩ + 𝔼⟨Φ⟩ 𝔼⟨K i (R₁₂)⟩ → 0`,

first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_ghirlandaGuerra_defect_weak_patterns_of_integral_eq_zero
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hp₀ : IsSelectedMinimizer ν f K α p₀)
    (hi : 0 < ν.real {i}) (hfi : f i = 0) (h0 : ∫ x, u i x ∂gaussianReal 0 1 = 0)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R) {Φ : ∀ q : ℝ × ℕ, (R → Fin q.2 → ℤˣ) → ℝ}
    (hΦ : ∀ q σ, |Φ q σ| ≤ 1) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ τ, Φ q (fun r => τ (some r)) *
        (∑ r ∈ Finset.univ.erase r₀, K i overlap[q.2, τ (some r₀), τ (some r)] -
          Fintype.card R * K i overlap[q.2, τ (some r₀), τ none])
          ∂(Measure.pi fun _ : Option R => typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x])
          ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]) +
      (∫ x, ∫ τ, Φ q τ ∂(Measure.pi fun _ : R => typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x])
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) *
        ∫ x, ∫ τ, K i overlap[q.2, τ 0, τ 1]
          ∂(Measure.pi fun _ : Fin 2 => typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x])
          ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]))
      ((𝓝[≠] 0).curry atTop) (𝓝 0) := by
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  exact tendsto_ghirlandaGuerra_defect_of_tendsto_weak_energy (ν := fun _ => ν) (ε := Prod.fst)
    (N := Prod.snd) (M := fun q => M q.2) hf.measurable hu hB (hK i) (tendsto_fst.mono_left hle)
    ((tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0))
    ((tendsto_id.atTop_of_tendsto_natCast_div hα hM).comp (tendsto_snd.mono_left hle)) hi
    (.of_forall fun _ => le_rfl) hfi h0
    (tendsto_integral_integral_abs_sub_weak_singleton hf hfu hu hB hK hα hM hp₀) r₀ hΦ

end SpinGlasses
