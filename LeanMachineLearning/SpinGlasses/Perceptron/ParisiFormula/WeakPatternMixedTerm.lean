/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue

/-!
# Many weak patterns act as a Gaussian energy

Consider the Ising perceptron with random activation functions `f θ`. Add `N / ε²` patterns with the
weak activation functions `ε u θ`. Each of them changes the free energy by a term of order `ε²`, so
all of them together change the free energy per spin by a term of order `1`. For `ε → 0` this change
is the one of a Gaussian energy with the covariance `N ξ(R)`, as in the mixed `p`-spin models. Here
`ξ(r)` is the mean over the weak types of `K θ r = 𝔼 u θ (X) u θ (Y)` for two standard Gaussian
variables with the covariance `r`. In the variational formula the change is the term
`1/2 (ξ(1) - ∫ ξ(q(s)) ds)`, which is linear in the law of the path.

The error is of order `ε³` for each pattern, uniformly in the path, and so of order `ε` in total.

The density of the patterns over the types is given by a measure: `ν` for the activation functions
`f θ` and `ε⁻² ν'` for the weak ones. By `randomPerceptronParisiValue_smul_measure` a measure `β ρ`
with a probability measure `ρ` is the model with `β N` patterns with random types of the law `ρ`.

## Main results

* `SpinGlasses.abs_randomPerceptronParisiValue_add_smul_measure_sub_le`: the variational value, with
  the error `B³ / 3 |ε| ν'(Θ)`.
* `SpinGlasses.tendsto_integral_isingPatternFreeEnergy_add_smul_measure`: the limit of the free
  energy for `N → ∞` and then `ε → 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν ν' : Measure Θ} {f u K : Θ → ℝ → ℝ} {B : ℝ}

/-- The expansion of the mean of the recursion over the types, if all types are weak. -/
private theorem abs_integral_monotonePathRecursion_const_mul_sub_le [IsFiniteMeasure ν]
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (ε : ℝ) :
    |∫ θ, monotonePathRecursion (fun x => ε * u θ x) 1 p ∂ν -
      (ε * (∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν) +
        ε ^ 2 / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
          ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν))| ≤ B ^ 3 / 3 * |ε| ^ 3 * ν.real univ := by
  have h := abs_integral_monotonePathRecursion_add_const_mul_sub_le (ν := ν) (f := fun _ => 0)
    (.of_abs_le (B := 0) measurable_const (by simp)) (fun _ => .inl rfl) hu hB hK hp ε
  have h0 : monotonePathRecursion (0 : ℝ → ℝ) 1 p = 0 := monotonePathRecursion_zero hp
  simpa only [Pi.zero_apply, zero_add, h0, integral_zero] using h

/-- The integrability conditions hold for the measure `ν + ε⁻² ν'` of the types and the activation
functions `f + ε u`, if `f` satisfies them for `ν` and `u` is bounded. -/
theorem isIntegrableActivation_add_smul_measure [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) (ε : ℝ) :
    IsIntegrableActivation (ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν') fun θ x => f θ x + ε * u θ x := by
  have hm : Measurable (uncurry fun θ x => f θ x + ε * u θ x) := hf.measurable.add (hu.const_mul ε)
  have hu' : IsIntegrableActivation ν' fun θ x => ε * u θ x :=
    .of_abs_le (hu.const_mul ε) (B := |ε| * B) fun θ x =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB θ x) (abs_nonneg ε))
  exact (hf.congr_ae hm (hν.mono fun θ h => by simp [h])).add_measure
    ((hu'.congr_ae hm (hν'.mono fun θ h => by simp [h])).smul_measure ENNReal.ofReal_ne_top)

/-- The integrability conditions hold for the law `ρ` of the types and the activation functions
`f + ε u`, if `b ρ = ν + ε⁻² ν'` with a number `b > 0`. -/
theorem isIntegrableActivation_add_of_smul_eq [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : Measure Θ} {b ε : ℝ} (hb : 0 < b)
    (hρ : ENNReal.ofReal b • ρ = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν') :
    IsIntegrableActivation ρ fun θ x => f θ x + ε * u θ x := by
  have h := (isIntegrableActivation_add_smul_measure hf hu hB hν hν' ε).smul_measure
    (c := (ENNReal.ofReal b)⁻¹) (by simpa using hb)
  rwa [← hρ, smul_smul, ENNReal.inv_mul_cancel (by simpa using hb) ENNReal.ofReal_ne_top,
    one_smul] at h

/-- The densities of a set of types, if `b ρ = ν + ε⁻² ν'` with a number `b ≥ 0`. -/
theorem mul_measureReal_eq_of_smul_eq_add [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {ρ : Measure Θ}
    {b ε : ℝ} (hb : 0 ≤ b) (hρ : ENNReal.ofReal b • ρ = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    (A : Set Θ) : b * ρ.real A = ν.real A + (ε ^ 2)⁻¹ * ν'.real A := by
  have := ν'.smul_finite (ENNReal.ofReal_ne_top (r := (ε ^ 2)⁻¹))
  have h := congrArg (fun μ : Measure Θ => μ.real A) hρ
  rw [measureReal_add_apply] at h
  simpa only [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg ε))] using h

/-- The expansion of the first term of the variational formula at a step path. -/
private theorem abs_integral_stepPathRecursion_add_smul_measure_sub_le [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ε : ℝ} (hε : ε ≠ 0)
    {k : ℕ} {ζ q : ℕ → ℝ} (hq : IsStepPath k ζ q) (hq1 : q k ≤ 1) :
    |∫ θ, stepPathRecursion (fun x => f θ x + ε * u θ x) 1 k ζ q
        ∂(ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν') -
      (ε⁻¹ * (∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν') +
        (∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
          1 / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν') -
            ∫ θ, (∫ s in (0 : ℝ)..1, K θ (stepPath k ζ q s)) ∂ν')))| ≤
      B ^ 3 / 3 * |ε| * ν'.real univ := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hm : Measurable (uncurry fun θ x => f θ x + ε * u θ x) := hf.measurable.add (hu.const_mul ε)
  have hu' : IsIntegrableActivation ν' fun θ x => ε * u θ x :=
    .of_abs_le (hu.const_mul ε) (B := |ε| * B) fun θ x =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB θ x) (abs_nonneg ε))
  have e1 : ∀ᵐ θ ∂ν, f θ = fun x => f θ x + ε * u θ x := hν.mono fun θ h => by simp [h]
  have e2 : ∀ᵐ θ ∂ν', (fun x => ε * u θ x) = fun x => f θ x + ε * u θ x :=
    hν'.mono fun θ h => by simp [h]
  have h1 := hf.congr_ae hm e1
  have h2 := hu'.congr_ae hm e2
  have h2' : IsIntegrableActivation (ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
      fun θ x => f θ x + ε * u θ x := h2.smul_measure ENNReal.ofReal_ne_top
  have h := abs_integral_monotonePathRecursion_const_mul_sub_le (ν := ν') hu hB hK
    (hq.isMonotonePath hq1) ε
  rw [hu'.integral_monotonePathRecursion_stepPath hq hq1] at h
  rw [integral_add_measure (h1.integrable_stepPathRecursion hq hq1)
    (h2'.integrable_stepPathRecursion hq hq1), integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [← integral_congr_ae (e1.mono fun θ h => congrArg (stepPathRecursion · 1 k ζ q) h),
    ← integral_congr_ae (e2.mono fun θ h => congrArg (stepPathRecursion · 1 k ζ q) h)]
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hε2.le)
  rw [← abs_of_pos (inv_pos.2 hε2), ← abs_mul, abs_of_pos (inv_pos.2 hε2)] at h'
  refine (congrArg abs ?_).trans_le (h'.trans_eq ?_)
  · field_simp
    ring
  · rw [← sq_abs ε]
    have := abs_pos.2 hε
    field_simp

/-- **The variational value for many weak patterns.** Let `ν` and `ν'` be finite measures on the
types. The patterns of density `ν` have the activation functions `f θ`, and the patterns of density
`ε⁻² ν'` have the weak activation functions `ε u θ` with `|u| ≤ B`. Up to an error of at most
`B³ / 3 |ε| ν'(Θ)`, the variational value is the sum of the constant `ε⁻¹ ∫ 𝔼 u θ (G) dν'` and of
the value of the functional
`q ↦ ∫ V_{f θ}(q) dν + 1/2 (∫ 𝔼 u θ (G)² dν' - ∫ ∫ K θ (q(s)) ds dν') + S(q)`.
The new term is the one of a Gaussian energy with the covariance `N ∫ K θ (R) dν'`. -/
theorem abs_randomPerceptronParisiValue_add_smul_measure_sub_le [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ε : ℝ} (hε : ε ≠ 0) :
    |randomPerceptronParisiValue (ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
        (fun θ x => f θ x + ε * u θ x) 1 -
      (ε⁻¹ * (∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν') +
        isingParisiValue fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
          1 / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν') -
            ∫ θ, (∫ s in (0 : ℝ)..1, K θ (stepPath k ζ q s)) ∂ν'))| ≤
      B ^ 3 / 3 * |ε| * ν'.real univ := by
  have hF := isIntegrableActivation_add_smul_measure hf hu hB hν hν' ε
  refine abs_isingParisiValue_sub_add_le (hF.mul_integral_le_mul_integral_stepPathRecursion
    zero_le_one) fun k ζ q hq hq1 => ?_
  rw [one_mul]
  exact abs_integral_stepPathRecursion_add_smul_measure_sub_le hf hu hB hK hν hν' hε hq hq1

/-- **The free energy with many weak patterns.** In the situation of
`abs_randomPerceptronParisiValue_add_smul_measure_sub_le`, let `β ε` be the total density of the
patterns and `ρ ε` the law of the type of a pattern, so that `β ε ρ ε = ν + ε⁻² ν'`. Let `M ε N` be
the number of patterns with `M ε N / N → β ε`. Then the mean free energy per spin, minus the
constant `ε⁻¹ ∫ 𝔼 u θ (G) dν'`, converges to the variational value with the additional term, first
for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_isingPatternFreeEnergy_add_smul_measure [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hν : ∀ᵐ θ ∂ν, u θ = 0) (hν' : ∀ᵐ θ ∂ν', f θ = 0) {ρ : ℝ → Measure Θ}
    [∀ ε, IsProbabilityMeasure (ρ ε)] {β : ℝ → ℝ} (hβ : ∀ ε ≠ 0, 0 < β ε)
    (hρ : ∀ ε ≠ 0, ENNReal.ofReal (β ε) • ρ ε = ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
    {M : ℝ → ℕ → ℕ} (hM : ∀ ε ≠ 0, Tendsto (fun N : ℕ => (M ε N : ℝ) / N) atTop (𝓝 (β ε))) :
    Tendsto (fun q : ℝ × ℕ => (q.2 : ℝ)⁻¹ *
        ∫ x, isingPatternFreeEnergy typedEnergy[q.2, fun θ x => f θ x + q.1 * u θ x] x
          ∂(Measure.pi fun _ : Fin (M q.1 q.2) => typedPatternLaw[ρ q.1, q.2]) -
        q.1⁻¹ * ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν') ((𝓝[≠] 0).curry atTop)
      (𝓝 (isingParisiValue fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
        1 / 2 * ((∫ θ, ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν') -
          ∫ θ, (∫ s in (0 : ℝ)..1, K θ (stepPath k ζ q s)) ∂ν'))) := by
  refine Tendsto.curry_nhds (F := fun ε (N : ℕ) => (N : ℝ)⁻¹ *
      ∫ x, isingPatternFreeEnergy typedEnergy[N, fun θ x => f θ x + ε * u θ x] x
        ∂(Measure.pi fun _ : Fin (M ε N) => typedPatternLaw[ρ ε, N]) -
      ε⁻¹ * ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν')
    (G := fun ε => randomPerceptronParisiValue (ν + ENNReal.ofReal (ε ^ 2)⁻¹ • ν')
      (fun θ x => f θ x + ε * u θ x) 1 - ε⁻¹ * ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν') ?_ ?_
  · refine eventually_mem_nhdsWithin.mono fun ε hε => ?_
    have hε : ε ≠ 0 := hε
    have hF : IsIntegrableActivation (ρ ε) fun θ x => f θ x + ε * u θ x :=
      isIntegrableActivation_add_of_smul_eq hf hu hB hν hν' (hβ ε hε) (hρ ε hε)
    rw [← hρ ε hε, randomPerceptronParisiValue_smul_measure, one_mul,
      ENNReal.toReal_ofReal (hβ ε hε).le]
    exact (hF.tendsto_integral_isingPatternFreeEnergy (hM ε hε)).sub_const _
  · have h0 : Tendsto (fun ε : ℝ => B ^ 3 / 3 * |ε| * ν'.real univ) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun ε hε => ?_) h0)
    rw [Real.norm_eq_abs, sub_sub]
    exact abs_randomPerceptronParisiValue_add_smul_measure_sub_le hf hu hB hK hν hν' hε

end SpinGlasses
