/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Probability.Gibbs.WeakIndependentEnergy
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConcentrationAtDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue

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
  refine Tendsto.curry_nhds (F := fun ε N => (∫ x, |(isingPatternFreeEnergy typedEnergy[N,
          fun θ x => f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)] x + C (ε, N)) -
        ∫ x, (isingPatternFreeEnergy typedEnergy[N, fun θ x =>
          f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)] x + C (ε, N))
            ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) / (N * ε ^ 2))
    (G := fun _ => 0) (.of_forall fun ε => ?_) tendsto_const_nhds
  have h := isIntegrableActivation_rescaled hf hu hB hsm hs ε y
  have h1 := ((h.tendsto_integral_abs_isingPatternFreeEnergy_sub hM).const_mul 2).div_const (ε ^ 2)
  rw [mul_zero, zero_div] at h1
  refine squeeze_zero' (.of_forall fun N => by positivity) ?_ h1
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hF := h.integrable_isingPatternFreeEnergy hN (M N)
  have hN' : (0 : ℝ) < N := by positivity
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
  rw [div_le_iff₀ hN']
  set F := isingPatternFreeEnergy typedEnergy[N, fun θ x =>
    f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)]
  set p := randomPerceptronParisiValue ν (fun θ x =>
    f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x)) α
  refine (integral_norm_sub_integral_le_two_mul (hF.add (integrable_const _))
    (N * p + C (ε, N))).trans_eq ?_
  rw [mul_assoc, mul_comm _ (N : ℝ), ← integral_const_mul (N : ℝ)]
  refine congrArg (fun z : ℝ => 2 * z) (integral_congr_ae (ae_of_all _ fun x => ?_))
  have e : F x + C (ε, N) - (N * p + C (ε, N)) = N * ((N : ℝ)⁻¹ * F x - p) := by
    linear_combination -mul_inv_cancel_left₀ hN'.ne' (F x)
  simp only [Pi.add_apply, Real.norm_eq_abs, e, abs_mul, Nat.abs_cast]

omit [MeasurableSpace Θ] in
/-- The energy with the strengths `1 + (y - 1) s θ` is affine in `y`. -/
private theorem log_sum_exp_weak_eq {N m : ℕ} (ε y : ℝ) (x : Fin m → Θ × (Fin N → ℝ)) :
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

/-- **The energy of the weak patterns is concentrated.** Let `p₀` be a minimizer of the variational
problem for `f`. Suppose that, for all `y ∈ (0, 2)`, no minimizer `p` for `f` has a larger value of
`∫ (1 + (y - 1) s θ)² ∫ K θ (p(r)) dr ν(dθ)`; this is true if the minimizer is unique. Let
`W = ∑ a, s (θ a) u (θ a) (·)` be the energy of the weak patterns with the weights `|s| ≤ 1`. Then
`𝔼⟨|W - 𝔼⟨W⟩|⟩ = o(N |ε|)` for the activation functions `f + ε u`, first for `N → ∞` and then for
`ε → 0`. -/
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
    (hmax : ∀ y ∈ Ioo (0 : ℝ) 2, ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α →
      ∫ θ, (1 + (y - 1) * s θ) ^ 2 * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν ≤
        ∫ θ, (1 + (y - 1) * s θ) ^ 2 * (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν) :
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
  have hg := (hasDerivAt_integral_sq_mul hsm hs ((integrable_integral_pow (ν := ν) hu hB 2).sub
    (integrable_integral_overlapFunction (ν := ν) hu hB hK hp₀))).const_mul (α / 2)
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
        (tendsto_rescaled_isingPatternFreeEnergy hf hu hB hsm hs hM
          (tendsto_randomPerceptronParisiValue_rescaled hf hfu hu hB hsm hs hK hα hp₀ hmin
            (mem_of_mem_nhds hy) (hmax y (mem_of_mem_nhds hy)))))
    (.of_forall fun y => tendsto_fluctuation hf hu hB hsm hs hM y fun q => q.2 * Real.log 2)
    hg.differentiableAt fun _ => rfl
  refine key.congr' (hε0.mono fun q hq => ?_)
  simp only [one_mul, sub_add_cancel, integral_const_mul, ← mul_sub, abs_mul]
  rw [← sq_abs q.1]
  have h1 : |q.1| ≠ 0 := abs_ne_zero.2 hq
  field_simp

variable [MeasurableSingletonClass Θ] {M : ℕ → ℕ} {p₀ : ℝ → ℝ} {i : Θ}

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
private theorem abs_indicator_singleton_le_one (θ : Θ) :
    |({i} : Set Θ).indicator (1 : Θ → ℝ) θ| ≤ 1 := by
  by_cases hθ : θ ∈ ({i} : Set Θ) <;> simp [hθ]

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
  have hone (g : Θ → ℝ) : ∫ θ, ({i} : Set Θ).indicator 1 θ * g θ ∂ν = ν.real {i} * g i := by
    simp only [← indicator_mul_left, Pi.one_apply, one_mul]
    rw [integral_indicator (measurableSet_singleton i), integral_singleton, smul_eq_mul]
  have hsm : Measurable (({i} : Set Θ).indicator (1 : Θ → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton i)
  have hsu : Measurable (uncurry fun θ x => ({i} : Set Θ).indicator (1 : Θ → ℝ) θ * u θ x) :=
    (hsm.comp measurable_fst).mul hum
  have hb (y : Θ × (Fin N → ℝ)) (σ : Fin N → ℤˣ) :
      |typedEnergy[N, fun θ x => ({i} : Set Θ).indicator (1 : Θ → ℝ) θ * u θ x] σ y| ≤ B := by
    refine (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hB _ _))
    by_cases hθ : y.1 ∈ ({i} : Set Θ) <;> simp [hθ]
  have hm := measurable_typedEnergy hsu (N := N)
  obtain ⟨h1, -, h2⟩ := integral_comp_field_moments hu hK (isGaussianProcess_patternField N)
    (fun σ => by
      rw [integral_comp_patternField hN (F := fun y => y) (by fun_prop), integral_id_gaussianReal])
    integral_patternField_mul_patternField
    (fun σ => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) σ) σ τ
  constructor
  · rw [integral_prod _ (.of_bound (hm σ).aestronglyMeasurable B (ae_of_all _ fun y => hb y σ))]
    simp only [integral_const_mul]
    rw [hone, h1]
  · have hi2 : Integrable (fun y => typedEnergy[N, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x]
        σ y * typedEnergy[N, fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x] τ y)
          typedPatternLaw[ν, N] :=
      .of_bound ((hm σ).mul (hm τ)).aestronglyMeasurable (B * B) (ae_of_all _ fun y =>
        (abs_mul _ _).trans_le (mul_le_mul (hb y σ) (hb y τ) (abs_nonneg _)
          ((abs_nonneg _).trans (hb y σ))))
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
    rw [hone, h2]

/-- The energy of the weak patterns of the type `i` is concentrated on the scale `M |ε|`, for `M +
1` patterns. -/
private theorem tendsto_integral_integral_abs_sub_weak_singleton
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hp₀ : IsMonotonePath 1 p₀)
    (hmin : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
      randomPerceptronParisiValue ν f α)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀) :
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
    hu hB (measurable_one.indicator (measurableSet_singleton i)) abs_indicator_singleton_le_one hK
    hα hM' hp₀ hmin fun y _ p hp hpP => (integral_congr_ae (ae_of_all _ fun θ => congrArg _ (by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae ((huniq p hp hpP).mono fun r hr => congrArg (K θ) hr)))).le
  have h2 := h1.mul ((hM'.inv₀ hα.ne').comp (tendsto_snd.mono_left hle))
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)] with q hq
  have hq2 : (q.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  simp only [Function.comp_apply, inv_div]
  push_cast
  field_simp

/-- **The Ghirlanda–Guerra identities from weak patterns.** Suppose that every minimizer of the
variational problem for `f` is equal to `p₀` almost everywhere. Let the type `i` have positive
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
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hp₀ : IsMonotonePath 1 p₀)
    (hmin : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
      randomPerceptronParisiValue ν f α)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀)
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
  have hN0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.2 ≠ 0 :=
    (tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)
  have hMt : Tendsto M atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((hM.pos_mul_atTop hα
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN)
  have key := tendsto_ghirlandaGuerra_defect_weak (l := (𝓝[≠] (0 : ℝ)).curry atTop)
    (μ := fun q : ℝ × ℕ => typedPatternLaw[ν, q.2])
    (U := fun q => typedEnergy[q.2, fun θ x => f θ x + q.1 * u θ x])
    (w := fun q => typedEnergy[q.2, fun θ x =>
      ({i} : Set Θ).indicator 1 θ * u θ x]) (A := fun q => {y | y.1 = i})
    (ε := fun q => q.1) (κ := fun q σ τ => ν.real {i} * K i overlap[q.2, σ, τ])
    (κ₀ := fun _ => ν.real {i} * K i 1) (Φ := Φ) (M := fun q => M q.2)
    (c := fun q => ∫ x, ∫ σ, ∑ a, typedEnergy[q.2, fun θ x =>
      ({i} : Set Θ).indicator 1 θ * u θ x] σ (x a)
            ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
            ∂(Measure.pi fun _ : Fin (M q.2 + 1) => typedPatternLaw[ν, q.2]))
    (B := B) (p := ν.real {i})
    (fun q => measurable_typedEnergy (hf.add_const_mul hu hB q.1).measurable)
    (fun q => measurable_typedEnergy (f := fun θ x => ({i} : Set Θ).indicator 1 θ * u θ x)
      (((measurable_one.indicator (measurableSet_singleton i)).comp
      measurable_fst).mul hu))
    (fun q σ y => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_indicator_singleton_le_one _)).trans (hB _ _)))
    (fun q => measurable_fst (measurableSet_singleton i)) hi (fun q => ?_)
    (fun q y hy σ => ?_) (fun q y hy σ => ?_) (hN0.mono fun q hq => ⟨fun σ => ?_, fun σ τ => ?_,
      fun σ => ?_⟩) hΦ r₀ (tendsto_fst.mono_left hle) (hMt.comp (tendsto_snd.mono_left hle)) ?_
  · have h3 := key.const_mul (ν.real {i})⁻¹
    rw [mul_zero] at h3
    refine h3.congr fun q => ?_
    have e1 (φ a b : ℝ) : φ * (ν.real {i} * a - Fintype.card R * (ν.real {i} * b)) =
        ν.real {i} * (φ * (a - Fintype.card R * b)) := by ring
    simp only [← Finset.mul_sum, e1, integral_const_mul]
    rw [mul_left_comm _ (ν.real {i}), ← mul_add, inv_mul_cancel_left₀ hi.ne']
  · have e : {y : Θ × (Fin q.2 → ℝ) | y.1 = i} = ({i} : Set Θ) ×ˢ Set.univ := by ext; simp
    rw [e, measureReal_prod_prod, probReal_univ, mul_one]
  · have hy' : y.1 = i := hy
    simp [hy', hfi]
  · have hy' : y.1 ≠ i := hy
    simp [hy']
  · exact (integral_weak_typedEnergy_moments (ν := ν) hq hu.of_uncurry_left hu hB (hK i) σ σ
      ).1.trans (by rw [h0, mul_zero])
  · exact (integral_weak_typedEnergy_moments (ν := ν) hq hu.of_uncurry_left hu hB (hK i) σ τ).2
  · rw [inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hq) σ]
  · exact tendsto_integral_integral_abs_sub_weak_singleton hf hfu hu hB hK hα hM hp₀ hmin huniq

end SpinGlasses
