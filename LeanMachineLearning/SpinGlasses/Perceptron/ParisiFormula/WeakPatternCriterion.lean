/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryNecessity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import Mathlib.Analysis.Convex.Deriv

/-!
# Weak patterns and the criterion for replica symmetry

This file applies the theorems of `WeakPatternConcentration.lean` to the Ising perceptron with one
activation function `g` of linear growth. The model contains two more types of patterns, with the
weak activation functions `ε v₁ sin` and `ε v₂ cos`. Their number is a positive fraction of the
number of spins, and `ε → 0` after `N → ∞`.

If `g` has bounded derivatives and `g''(x) ≥ κ / cosh (k x)`, then the minimizer of the variational
problem is unique. So the criterion for replica symmetry with one variable is equivalent to the
concentration of the overlap. Such functions are convex and not constant, so they are not bounded.

## Main results

* `SpinGlasses.randomPerceptronParisiValue_eq_of_forall_ne`: the variational value, if only one type
  has an activation function that is not zero.
* `SpinGlasses.tendsto_integral_sq_overlap_sub_weak_patterns_perceptron_iff`: the overlap
  concentrates at `c` if and only if the constant path `c` is the unique minimizer.
* `SpinGlasses.tendsto_integral_sq_overlap_sub_weak_patterns_iff_criterion`: for convex functions,
  the overlap concentrates if and only if the criterion holds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} {α c : ℝ} {M : ℕ → ℕ}

omit [IsProbabilityMeasure ν] in
/-- If only the type `o` has an activation function that is not zero, then the mean of the recursion
over the types is its value for `f o` times the probability of `o`. -/
theorem integral_monotonePathRecursion_eq_mul_of_forall_ne {o : Θ} (h : ∀ θ, θ ≠ o → f θ = 0)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν = ν.real {o} * monotonePathRecursion (f o) 1 p := by
  have e : (fun θ => monotonePathRecursion (f θ) 1 p) =
      ({o} : Set Θ).indicator fun _ => monotonePathRecursion (f o) 1 p := by
    funext θ
    by_cases hθ : θ = o
    · simp [hθ]
    · rw [indicator_of_notMem (by simpa using hθ), h θ hθ, Pi.zero_def,
        monotonePathRecursion_zero hp]
  rw [e, integral_indicator_const _ (measurableSet_singleton o), smul_eq_mul]

/-- **One activation function with a random number of patterns.** If only the type `o` has an
activation function that is not zero, and `f o` has linear growth, then the variational value is the
one for the single function `f o` and the density `α ν {o}`. -/
theorem randomPerceptronParisiValue_eq_of_forall_ne {o : Θ} (hf : f o ∈ measurableLinearGrowth)
    (h : ∀ θ, θ ≠ o → f θ = 0) (hα : 0 ≤ α) :
    randomPerceptronParisiValue ν f α = perceptronParisiValue (f o) (α * ν.real {o}) := by
  classical
  have hm : Measurable (uncurry f) := by
    have e : uncurry f = fun z => if z.1 = o then f o z.2 else 0 := by
      funext ⟨θ, x⟩
      by_cases hθ : θ = o <;> simp [hθ, h θ]
    rw [e]
    exact .ite (measurable_fst (measurableSet_singleton o)) (hf.1.comp measurable_snd)
      measurable_const
  obtain ⟨C, hC, hfC⟩ := hf.2.exists_abs_le_one_add_abs
  have hI : IsIntegrableActivation ν f :=
    .of_abs_le_add_mul_abs hm (k := fun _ => C) (integrable_const C) (L := fun _ => C)
      (memLp_const C) fun θ y => by
      by_cases hθ : θ = o
      · rw [hθ]
        exact (hfC y).trans_eq (by ring)
      · rw [h θ hθ, Pi.zero_apply, abs_zero]
        positivity
  rw [← EReal.coe_eq_coe_iff, hI.coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath hα,
    coe_perceptronParisiValue hf.1 hf.2 (mul_nonneg hα measureReal_nonneg),
    ← iInf_isMonotonePath_eq hf.1 hf.2]
  exact iInf_congr fun p => iInf_congr fun hp => by
    rw [integral_monotonePathRecursion_eq_mul_of_forall_ne h hp, mul_assoc]

/-- **The equivalence for one activation function.** Let `g` be a measurable function of linear
growth. Consider the Ising perceptron with three types of patterns, which have the activation
functions `g`, `ε v₁ sin` and `ε v₂ cos` and the densities `β ν {0}`, `β ν {1}` and `β ν {2}`. Let
`α = β ν {0}`, and suppose that the minimizer of the variational problem for `g` and `α` is unique
almost everywhere. Then the overlap concentrates at `c`, first for `N → ∞` and then for `ε → 0`, for
all `v₁, v₂ ∈ (0, 1]`, if and only if the constant path `c` is this minimizer. -/
theorem tendsto_integral_sq_overlap_sub_weak_patterns_perceptron_iff {ν : Measure (Fin 3)}
    [IsProbabilityMeasure ν] (hν : ∀ θ, ν.real {θ} ≠ 0) {g : ℝ → ℝ}
    (hg : g ∈ measurableLinearGrowth) {β : ℝ} (hβ : 0 < β) (hα : α = β * ν.real {0})
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β))
    (huniq : ∀ p p', IsMonotonePath 1 p → IsMonotonePath 1 p' →
      ((α * monotonePathRecursion g 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue g α →
      ((α * monotonePathRecursion g 1 p' : ℝ) : EReal) + isingEntropy p' =
        perceptronParisiValue g α → p =ᵐ[volume.restrict (Ioo 0 1)] p') :
    (∀ v : Fin 3 → ℝ, (∀ θ, v θ ∈ Ioc 0 1) →
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', (overlap[q.2, σ, σ'] - c) ^ 2
        ∂typedGibbs[q.2, fun θ x => (![g, 0, 0] : Fin 3 → ℝ → ℝ) θ x +
          q.1 * (v θ * (![0, Real.sin, Real.cos] : Fin 3 → ℝ → ℝ) θ x), x]
        ∂typedGibbs[q.2, fun θ x => (![g, 0, 0] : Fin 3 → ℝ → ℝ) θ x +
          q.1 * (v θ * (![0, Real.sin, Real.cos] : Fin 3 → ℝ → ℝ) θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 0)) ↔
    c ∈ Icc 0 1 ∧ ((α * monotonePathRecursion g 1 (fun _ => c) : ℝ) : EReal) +
      isingEntropy (fun _ => c) = perceptronParisiValue g α := by
  have hf (θ : Fin 3) : (![g, 0, 0] : Fin 3 → ℝ → ℝ) θ ∈ measurableLinearGrowth := by
    fin_cases θ
    exacts [hg, zero_mem _, zero_mem _]
  have h0 (θ : Fin 3) (hθ : θ ≠ 0) : (![g, 0, 0] : Fin 3 → ℝ → ℝ) θ = 0 := by
    fin_cases θ
    exacts [absurd rfl hθ, rfl, rfl]
  have hP := randomPerceptronParisiValue_eq_of_forall_ne (ν := ν) hg h0 hβ.le
  have hV (p : ℝ → ℝ) (hp : IsMonotonePath 1 p) :
      β * ∫ θ, monotonePathRecursion ((![g, 0, 0] : Fin 3 → ℝ → ℝ) θ) 1 p ∂ν =
        α * monotonePathRecursion g 1 p := by
    rw [integral_monotonePathRecursion_eq_mul_of_forall_ne h0 hp, hα, mul_assoc]
    rfl
  rw [← hα] at hP
  have key := tendsto_integral_sq_overlap_sub_weak_patterns_iff (ν := ν) (c := c)
    (u := ![0, Real.sin, Real.cos]) (i := 1) (j := 2) (.of_finite hf) rfl rfl rfl rfl
    (fun θ h1 h2 => by
      fin_cases θ
      exacts [rfl, absurd rfl h1, absurd rfl h2]) (hν 1) (hν 2) hβ hM fun p p' hp hp' h1 h2 => by
        rw [hV p hp, hP] at h1
        rw [hV p' hp', hP] at h2
        exact huniq p p' hp hp' h1 h2
  refine key.trans (and_congr_right fun hc => ?_)
  rw [hV _ ⟨monotoneOn_const, fun _ _ => hc⟩, hP]
  rfl

/-- **For convex activation functions the criterion for replica symmetry is equivalent to the
concentration of the overlap.** Let `g` have bounded first and second derivatives with
`g''(x) ≥ κ / cosh (k x)` and `κ > 0`. So `g` is convex and not bounded. Let
`c = 𝔼 tanh² (√r Z)` with `r ≥ 0`. In the model with two types of weak patterns of
`tendsto_integral_sq_overlap_sub_weak_patterns_perceptron_iff` the overlap concentrates at `c` if
and only if the criterion for replica symmetry with one variable holds. -/
theorem tendsto_integral_sq_overlap_sub_weak_patterns_iff_criterion {ν : Measure (Fin 3)}
    [IsProbabilityMeasure ν] (hν : ∀ θ, ν.real {θ} ≠ 0) {g : ℝ → ℝ} {D D₂ κ k r : ℝ}
    (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D) (hg' : Differentiable ℝ (deriv g))
    (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) (hκ : 0 < κ)
    (hgκ : ∀ x, κ * (Real.cosh (k * x))⁻¹ ≤ deriv (deriv g) x) {β : ℝ} (hβ : 0 < β)
    (hα : α = β * ν.real {0}) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 β))
    (hr : 0 ≤ r) (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    (∀ v : Fin 3 → ℝ, (∀ θ, v θ ∈ Ioc 0 1) →
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', (overlap[q.2, σ, σ'] - c) ^ 2
        ∂typedGibbs[q.2, fun θ x => (![g, 0, 0] : Fin 3 → ℝ → ℝ) θ x +
          q.1 * (v θ * (![0, Real.sin, Real.cos] : Fin 3 → ℝ → ℝ) θ x), x]
        ∂typedGibbs[q.2, fun θ x => (![g, 0, 0] : Fin 3 → ℝ → ℝ) θ x +
          q.1 * (v θ * (![0, Real.sin, Real.cos] : Fin 3 → ℝ → ℝ) θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 0)) ↔
    ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment g 1 c s) + r * c +
      (∫ s in r..t, fieldSecondMoment r s) ≤ t * v := by
  have hα0 : 0 < α := hα ▸ mul_pos hβ (measureReal_nonneg.lt_of_ne' (hν 0))
  have hL := hg.lipschitzWith_of_abs_deriv_le hD
  have hm := hg.continuous.measurable
  have hO := hL.isBigO_one_add_abs
  have hconv : ConvexOn ℝ univ g := convexOn_univ_of_deriv2_nonneg hg hg' fun x => by
    simpa using (mul_nonneg hκ.le (inv_nonneg.2 (Real.cosh_pos _).le)).trans (hgκ x)
  have hc1 : c ∈ Icc (0 : ℝ) 1 := hc ▸ integral_tanh_sq_mem_Icc _
  obtain ⟨p₀, -, -, huniq⟩ := exists_isMonotonePath_eq_perceptronParisiValue_and_forall_ae_eq hg hD
    hg' hD₂ hκ hgκ hα0
  refine (tendsto_integral_sq_overlap_sub_weak_patterns_perceptron_iff hν ⟨hm, hO⟩ hβ hα hM
    fun p p' hp hp' h h' => (huniq p hp h).trans (huniq p' hp' h').symm).trans ?_
  have hp := isStepPath_const hc1.1
  have hp1 : κ[c] 1 ≤ 1 := by simpa using hc1.2
  have hae : stepPath 1 (fun p => p) κ[c] =ᵐ[volume.restrict (Ioo 0 1)] fun _ => c :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => stepPath_const c hu.1.le
  rw [and_iff_right hc1, ← perceptronParisiValue_eq_const_iff hL hconv hα0.le hr hc, eq_comm,
    ← monotonePathRecursion_stepPath hm hO hp hp1]
  rw [isingEntropy_congr_ae hae,
    (isPathContinuous_monotonePathRecursion hm hO 1).congr_ae (hp.isMonotonePath hp1)
      ⟨monotoneOn_const, fun _ _ => hc1⟩ hae]

end SpinGlasses
