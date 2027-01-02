/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.LogMeanExpQuadratic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ActivationMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternCriterion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlapArray
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlapLaw

/-!
# The overlap is random in the phase without replica symmetry

If no constant path is a minimizer of the variational formula of the Ising perceptron, then the
limit of the overlap of two replicas is not a constant. This file proves this for the model with
weak additional patterns of `WeakPatternOverlapArray.lean`. The patterns of one type `o` have the
activation function `f o`, and their density is `α`. The other patterns have bounded weak functions
`ε u θ`, and among them are multiples of `sin (√n x) + cos (√n x)` for all `n ≥ 1`. The number of
spins tends to infinity first, and then `ε → 0`.

In this limit the law of the whole array of overlaps converges to a law `Γ` with the
Ghirlanda–Guerra identities. By Panchenko's theorem, `Γ` is ultrametric
(`IsGhirlandaGuerraOverlapLaw.ae_min_le`). The new statement is that the overlap of two replicas is
not equal to a constant under `Γ`. The weak patterns are part of the model; the file has no
statement about the model without them.

## Main results

* `SpinGlasses.exists_tendsto_overlapArray_of_forall_ne`: the limit of the law of the array for one
  activation function with integrability conditions and a unique minimizer.
* `SpinGlasses.exists_tendsto_overlapArray_ne_dirac_of_convexOn`: a random overlap for convex
  Lipschitz functions, if no constant path is a minimizer.
* `SpinGlasses.exists_strength_tendsto_overlapArray_ne_dirac`: the same without convexity, for
  strengths of the weak patterns that are arbitrarily close to `1`.
* `SpinGlasses.exists_tendsto_overlapArray_ne_dirac_of_even`: a random overlap for even convex
  Lipschitz functions with `α F''(0)² > 1`, where `F x = log 𝔼 exp f(x + G)`.
* `SpinGlasses.exists_tendsto_overlapArray_ne_dirac_log_cosh`: the function `log cosh (γ x)` with
  `α γ⁴ > 1`, the model with two layers of signs.
* `SpinGlasses.exists_tendsto_overlapArray_ne_dirac_half_mul_sq`: the function `b x² / 2` with
  `b < 1` and `b (1 + √α) > 1`, the Hopfield model with Gaussian patterns.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 2.4 and 3.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν] {f u : Θ → ℝ → ℝ} {o : Θ} {i : ℕ → Θ} {a : ℕ → ℝ} {B α β : ℝ}
  {p₀ : ℝ → ℝ} {M : ℕ → ℕ}

/-- If the number `P` is smaller than the value of the functional at every constant path, then a
path with the value `P` is not constant almost everywhere. -/
theorem not_ae_eq_const_of_forall_lt_const {f : ℝ → ℝ} (hm : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) {P : EReal}
    (hP : ∀ q ∈ Icc (0 : ℝ) 1, P < ((α * stepPathRecursion f 1 1 (fun p => p) κ[q] : ℝ) : EReal) +
      isingEntropy (stepPath 1 (fun p => p) κ[q])) (hp₀ : IsMonotonePath 1 p₀)
    (h : ((α * monotonePathRecursion f 1 p₀ : ℝ) : EReal) + isingEntropy p₀ = P) (c : ℝ) :
    ¬ p₀ =ᵐ[volume.restrict (Ioo 0 1)] fun _ => c := by
  intro hc
  have hc1 := hp₀.mem_Icc_of_ae_eq_const hc
  have hi' : Integrable (fun y => f (√1 * y)) (gaussianReal 0 1) := by simpa using hi
  have he' : Integrable (fun y => Real.exp (f (√1 * y))) (gaussianReal 0 1) := by simpa using he
  have hs := isStepPath_const hc1.1
  have hs1 : κ[c] 1 ≤ 1 := by simpa using hc1.2
  have hae : p₀ =ᵐ[volume.restrict (Ioo 0 1)] stepPath 1 (fun p => p) κ[c] := hc.trans
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => (stepPath_const c hu.1.le).symm)
  refine (hP c hc1).ne (h.symm.trans ?_)
  rw [isingEntropy_congr_ae hae, (isPathContinuous_monotonePathRecursion_of_integrable hm hi'
    he').congr_ae hp₀ (hs.isMonotonePath hs1) hae,
    monotonePathRecursion_stepPath_of_integrable hm hi' he' hs hs1]

/-- **The limit of the overlap array for one activation function.** The patterns of the type `o`
have the activation function `f o`, and their density is `α`. The other patterns have the weak
functions `ε u θ`. They are bounded, and the types `i n` have multiples of the functions
`sin (√(n + 1) x) + cos (√(n + 1) x)`. Let `f o (G)` and `exp f o (G)` be integrable for a
standard Gaussian variable `G`, and let `p₀` be the unique minimizer of the variational problem for
`f o` and `α`. Then the law `Λ (ε, N)` of the array of all overlaps converges, first for `N → ∞` and
then for `ε → 0`, to a law with the Ghirlanda–Guerra identities and the quantile path `p₀`. -/
theorem exists_tendsto_overlapArray_of_forall_ne (hm : Measurable (f o))
    (hf : Integrable (f o) (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f o y)) (gaussianReal 0 1))
    (hf0 : ∀ θ, θ ≠ o → f θ = 0) (hu0 : u o = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0)
    (hβ : 0 < β) (hα : α = β * ν.real {o})
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β)) (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * monotonePathRecursion (f o) 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue (f o) α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀)
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      IsQuantilePath Γ.toMeasure p₀ ∧ Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  obtain ⟨Γ, hΓ, hq⟩ := hp₀.exists_isGhirlandaGuerraOverlapLaw
  refine ⟨Γ, hΓ, hq, tendsto_overlapArray_weak_patterns_of_dense_span
    (isIntegrableActivation_of_forall_ne hm hf he hf0)
    (fun θ => (eq_or_ne θ o).symm.imp (hf0 θ) fun hθ => by rw [hθ, hu0]) hu hB (fun _ _ _ => rfl)
    (dense_span_overlapFunction_sin_add_cos hi ha hν) hβ hM
    ((isIntegrableActivation_of_forall_ne hm hf he hf0).isSelectedMinimizer_of_forall_ae_eq hβ.le
      hp₀ fun p hp hpP => ?_) hΓ hq hΛ⟩
  rw [randomPerceptronParisiValue_eq_of_forall_ne hm hf he hf0 hβ.le,
    integral_monotonePathRecursion_eq_mul_of_forall_ne hf0 hp, ← mul_assoc, ← hα] at hpP
  exact huniq p hp hpP

/-- **The overlap is random if no constant path is a minimizer.** Let `f o` be convex and Lipschitz,
and let every constant path have a value larger than the variational value for `f o` and `α`. In the
model with weak patterns of `exists_tendsto_overlapArray_of_forall_ne`, the law of the array of all
overlaps converges to a law `Γ` with the Ghirlanda–Guerra identities, and the overlap of two
replicas is not equal to a constant under `Γ`. -/
theorem exists_tendsto_overlapArray_ne_dirac_of_convexOn {L : ℝ≥0} (hL : LipschitzWith L (f o))
    (hconv : ConvexOn ℝ univ (f o))
    (hf0 : ∀ θ, θ ≠ o → f θ = 0) (hu0 : u o = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0)
    (hβ : 0 < β) (hα : α = β * ν.real {o})
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β))
    (hP : ∀ q ∈ Icc (0 : ℝ) 1, (perceptronParisiValue (f o) α : EReal) <
      ((α * stepPathRecursion (f o) 1 1 (fun p => p) κ[q] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[q]))
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      (∀ c, (Γ.toMeasure.map fun R => R 0 1) ≠ Measure.dirac c) ∧
        Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  have hα0 : 0 ≤ α := hα ▸ mul_nonneg hβ.le measureReal_nonneg
  have hm := hL.continuous.measurable
  have hO := hL.isBigO_one_add_abs
  have he := integrable_and_integrable_exp_of_isBigO hm hO
  obtain ⟨p₀, hp₀, h⟩ := exists_isMonotonePath_eq_perceptronParisiValue hm he.1 he.2 hα0
  obtain ⟨Γ, hΓ, hq, hlim⟩ := exists_tendsto_overlapArray_of_forall_ne hm he.1 he.2 hf0 hu0
    hu hB hi ha hν hβ hα hM hp₀
    (fun p hp hpP => ae_eq_of_add_isingEntropy_eq_perceptronParisiValue hL hconv hα0 hp
      hp₀ hpP h) hΛ
  exact ⟨Γ, hΓ, fun c => hq.map_eq_dirac_iff.not.2
    (not_ae_eq_const_of_forall_lt_const hm he.1 he.2 hP hp₀ h c), hlim⟩

/-- **The overlap is random if no constant path is a minimizer, for general activations.** Let `f o`
and `exp f o` be integrable for the Gaussian law, and let every constant path have a value larger
than the variational value for `f o` and `α`. The function `f o` need not be convex, and there can
be several minimizers. Let the weak functions be as in `exists_tendsto_overlapArray_of_forall_ne`.
Then for each `δ > 0` there are strengths `v > 0` with `|v - 1| ≤ δ`, such that for the weak
functions `ε v θ u θ` the law of the array of all overlaps converges to a law `Γ` with the
Ghirlanda–Guerra identities, and the overlap of two replicas is not equal to a constant under
`Γ`. -/
theorem exists_strength_tendsto_overlapArray_ne_dirac (hm : Measurable (f o))
    (hf : Integrable (f o) (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f o y)) (gaussianReal 0 1))
    (hf0 : ∀ θ, θ ≠ o → f θ = 0) (hu0 : u o = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hβ : 0 < β) (hα : α = β * ν.real {o})
    (hP : ∀ q ∈ Icc (0 : ℝ) 1, (perceptronParisiValue (f o) α : EReal) <
      ((α * stepPathRecursion (f o) 1 1 (fun p => p) κ[q] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[q])) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Θ → ℝ, Measurable v ∧ (∀ θ, 0 < v θ) ∧ (∀ θ, |v θ - 1| ≤ δ) ∧
      ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
        (∀ c, (Γ.toMeasure.map fun R => R 0 1) ≠ Measure.dirac c) ∧
        ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β) →
          ∀ Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ),
            (∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) =>
              typedPatternLaw[ν, q.2]).bind fun x => Measure.infinitePi fun _ : ℕ =>
                typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]).map
                  fun σ l l' => overlap[q.2, σ l, σ l']) →
            Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  obtain ⟨v, hvm, hv0, hv1, p₀, Γ, hmin, hq, hΓ, hlim⟩ :=
    exists_strength_tendsto_overlapArray_of_dense_span
      (isIntegrableActivation_of_forall_ne (ν := ν) hm hf he hf0)
      (fun θ => (eq_or_ne θ o).symm.imp (hf0 θ) fun hθ => by rw [hθ, hu0]) hu hB (fun _ _ _ => rfl)
      (dense_span_overlapFunction_sin_add_cos hi ha hν) hβ hδ
  refine ⟨v, hvm, hv0, hv1, Γ, hΓ, fun c => hq.map_eq_dirac_iff.not.2
    (not_ae_eq_const_of_forall_lt_const hm hf he hP hq.isMonotonePath ?_ c), hlim⟩
  rwa [randomPerceptronParisiValue_eq_of_forall_ne hm hf he hf0 hβ.le,
    integral_monotonePathRecursion_eq_mul_of_forall_ne hf0 hq.isMonotonePath, ← mul_assoc, ← hα]
      at hmin

/-- **The overlap is random for even convex activations at high density.** Let `f o` be even, convex
and Lipschitz, and let `α F''(0)² > 1` with `F x = log 𝔼 exp (f o (x + G))` for a standard Gaussian
variable `G`. In the model with weak patterns of `exists_tendsto_overlapArray_of_forall_ne`, the law
of the array of all overlaps converges to a law `Γ` with the Ghirlanda–Guerra identities, and the
overlap of two replicas is not equal to a constant under `Γ`. -/
theorem exists_tendsto_overlapArray_ne_dirac_of_even {L : ℝ≥0} (hL : LipschitzWith L (f o))
    (hconv : ConvexOn ℝ univ (f o)) (heven : ∀ x, f o (-x) = f o x)
    (hf0 : ∀ θ, θ ≠ o → f θ = 0) (hu0 : u o = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0)
    (hβ : 0 < β) (hα : α = β * ν.real {o})
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β))
    (h0 : 1 < α * deriv (deriv fun x =>
      Real.log (∫ y, Real.exp (f o (x + y)) ∂gaussianReal 0 1)) 0 ^ 2)
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      (∀ c, (Γ.toMeasure.map fun R => R 0 1) ≠ Measure.dirac c) ∧
        Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  refine exists_tendsto_overlapArray_ne_dirac_of_convexOn hL hconv hf0 hu0 hu hB hi ha hν hβ
    hα hM
    (fun q hq => perceptronParisiValue_lt_const_of_even (C := L) hL.continuous.measurable
      (fun x y => ?_) heven (hα ▸ mul_nonneg hβ.le measureReal_nonneg) hq fun _ => h0) hΛ
  have h1 := hL.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h1
  linarith [L.coe_nonneg]

/-- **The overlap is random for two layers of signs beyond the transition.** Let
`f o x = log cosh (γ x)` and `α γ⁴ > 1`. This function is the energy of one hidden sign. In the
model with weak patterns of `exists_tendsto_overlapArray_of_forall_ne`, the law of the array of all
overlaps converges to a law `Γ` with the Ghirlanda–Guerra identities, and the overlap of two
replicas is not equal to a constant under `Γ`. -/
theorem exists_tendsto_overlapArray_ne_dirac_log_cosh {γ : ℝ}
    (hf : f o = fun x => Real.log (Real.cosh (γ * x))) (hf0 : ∀ θ, θ ≠ o → f θ = 0) (hu0 : u o = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0)
    (hβ : 0 < β) (hα : α = β * ν.real {o})
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β)) (hγ : 1 < α * γ ^ 4)
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      (∀ c, (Γ.toMeasure.map fun R => R 0 1) ≠ Measure.dirac c) ∧
        Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  have hL : LipschitzWith (1 * ‖γ‖₊) fun x => Real.log (Real.cosh (γ * x)) :=
    Real.lipschitzWith_log_cosh.comp (lipschitzWith_smul γ)
  have hconv : ConvexOn ℝ univ fun x => Real.log (Real.cosh (γ * x)) :=
    Real.convexOn_log_cosh.comp_linearMap (LinearMap.mul ℝ ℝ γ)
  exact exists_tendsto_overlapArray_ne_dirac_of_convexOn (hf ▸ hL) (hf ▸ hconv) hf0 hu0 hu
    hB hi ha hν hβ hα hM
    (fun q hq => by rw [hf]; exact perceptronParisiValue_lt_const_log_cosh hγ hq) hΛ

/-- **The overlap is random in the Hopfield model with Gaussian patterns below the critical
temperature.** Let `f o x = b x² / 2` with `0 ≤ b < 1` and `b (1 + √α) > 1`. In the model with weak
patterns of `exists_tendsto_overlapArray_of_forall_ne`, the law of the array of all overlaps
converges to a law `Γ` with the Ghirlanda–Guerra identities, and the overlap of two replicas is not
equal to a constant under `Γ`. The condition `b < 1` is the integrability of `exp (b G² / 2)`. -/
theorem exists_tendsto_overlapArray_ne_dirac_half_mul_sq {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    (hf : f o = fun x => b / 2 * x ^ 2) (hf0 : ∀ θ, θ ≠ o → f θ = 0) (hu0 : u o = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * (Real.sin (√(n + 1) * x) + Real.cos (√(n + 1) * x)))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0)
    (hβ : 0 < β) (hα : α = β * ν.real {o})
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β)) (hbα : 1 < b * (1 + √α))
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      (∀ c, (Γ.toMeasure.map fun R => R 0 1) ≠ Measure.dirac c) ∧
        Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  have hα0 : 0 < α := by
    rw [← Real.sqrt_pos]
    nlinarith [Real.sqrt_nonneg α]
  have he := integrable_and_integrable_exp_half_mul_sq hb1
  obtain ⟨P, p₀, hp₀, h0, h, hmin⟩ := exists_quadraticPathValue_add_isingEntropy_eq hb hα0
  have hP := perceptronParisiValue_half_mul_sq_eq_of_isMinimizer hb hb1 hα0 hp₀ h0 h
    fun p hp hD => (hmin p hp hD).1
  have hD (p : ℝ → ℝ) (hp : IsMonotonePath 1 p) : 0 < quadraticPathDenom b p 0 := by
    rw [hp.quadraticPathDenom_zero]
    nlinarith [mul_nonneg hb hp.integral_mem_Icc.1]
  obtain ⟨Γ, hΓ, hq, hlim⟩ := exists_tendsto_overlapArray_of_forall_ne (p₀ := p₀)
    (hf ▸ by fun_prop) (hf ▸ he.1) (by simpa only [hf] using he.2) hf0 hu0 hu hB hi ha hν hβ
      hα hM hp₀ (fun p hp hpP => (hmin p hp (hD p hp)).2 (by
        rwa [hf, hP, hp.monotonePathRecursion_half_mul_sq hb hb1] at hpP)) hΛ
  exact ⟨Γ, hΓ, fun c => hq.map_eq_dirac_iff.not.2
    (not_ae_eq_const_of_quadraticPathValue_add_isingEntropy_eq hb hα0 hbα hp₀ h0 h
      (fun p hp hD => (hmin p hp hD).1) c), hlim⟩

end SpinGlasses
