/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExposedMaximizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalPerturbation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue

/-!
# The minimizer that the weak patterns select

The variational problem for random activation functions `f θ` can have several minimizers. Weak
patterns with the activation functions `ε u θ` change the variational value by a term of order `ε²`.
By `WeakPatternValue.lean` this term is determined by the largest mean of `∫ K θ (p(r)) dr` over the
types `θ`, among all minimizers `p`. Here `K θ` is the overlap function of `u θ`. So the weak
patterns select the minimizers with the largest mean. If all of them have the same functions
`θ ↦ ∫ K θ (p(r)) dr`, the overlaps of the perturbed model converge
(`WeakPatternOverlapArray.lean`).

This is true for a unique minimizer. This file shows that it is also true in general after a small
change of the strengths of the weak patterns. Let `k p θ = ∫ K θ (p(r)) dr`. Take a minimizer `p₀`
with the largest mean of `k p + δ (k p)² / 2`, and multiply `u θ` by `√(1 + δ k p₀ θ)`. This
multiplies `k p θ` by `1 + δ k p₀ θ`. For each minimizer `p`, the weighted mean of `k p₀ - k p` is
at least `δ / 2` times the mean of `(k p₀ - k p)²`.

## Main definitions

* `SpinGlasses.IsSelectedMinimizer`: a minimizer with the largest mean of `∫ K θ (p(r)) dr`, such
  that every other minimizer with this mean has the same function `θ ↦ ∫ K θ (p(r)) dr` almost
  everywhere.

## Main results

* `SpinGlasses.IsIntegrableActivation.isSelectedMinimizer_of_forall_ae_eq`: a unique minimizer is
  selected.
* `SpinGlasses.IsIntegrableActivation.exists_strength_isSelectedMinimizer`: strengths arbitrarily
  close to `1` for which some minimizer is selected.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f u K : Θ → ℝ → ℝ} {B α : ℝ}
  {p₀ : ℝ → ℝ}

/-- **The selected minimizer.** The path `p₀` is a minimizer of the variational problem for the
random activation functions `f` and the density `α`. Among all minimizers it has the largest mean of
`∫ K θ (p(r)) dr` over the types `θ`. Each minimizer with the same mean has the same value of
`∫ K θ (p(r)) dr` as `p₀` for almost every type `θ`. -/
structure IsSelectedMinimizer (ν : Measure Θ) (f K : Θ → ℝ → ℝ) (α : ℝ) (p₀ : ℝ → ℝ) : Prop where
  /-- The path is nondecreasing with values in `[0, 1]`. -/
  isMonotonePath : IsMonotonePath 1 p₀
  /-- The path is a minimizer. -/
  add_isingEntropy_eq : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) +
    isingEntropy p₀ = randomPerceptronParisiValue ν f α
  /-- No minimizer has a larger mean. -/
  integral_le : ∀ p, IsMonotonePath 1 p →
    ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
      randomPerceptronParisiValue ν f α →
    ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν ≤ ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν
  /-- Each minimizer with the same mean has the same values for almost every type. -/
  ae_eq : ∀ p, IsMonotonePath 1 p →
    ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
      randomPerceptronParisiValue ν f α →
    ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν = ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν →
    ∀ᵐ θ ∂ν, ∫ r in (0 : ℝ)..1, K θ (p r) = ∫ r in (0 : ℝ)..1, K θ (p₀ r)

variable [IsProbabilityMeasure ν]

/-- A minimizer that is unique almost everywhere is selected, for all overlap functions. -/
theorem IsIntegrableActivation.isSelectedMinimizer_of_forall_ae_eq (hf : IsIntegrableActivation ν f)
    (hα : 0 ≤ α) (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀) :
    IsSelectedMinimizer ν f K α p₀ := by
  have h (p : ℝ → ℝ) (hp : IsMonotonePath 1 p)
      (hpP : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α) (θ : Θ) :
      ∫ r in (0 : ℝ)..1, K θ (p r) = ∫ r in (0 : ℝ)..1, K θ (p₀ r) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((huniq p hp hpP).mono fun r hr => congrArg (K θ) hr)
  refine ⟨hp₀, ?_, fun p hp hpP => (integral_congr_ae (ae_of_all _ (h p hp hpP))).le,
    fun p hp hpP _ => ae_of_all _ (h p hp hpP)⟩
  obtain ⟨p, hp, hpP⟩ := hf.exists_isMonotonePath_eq_randomPerceptronParisiValue hα
  have hae := huniq p hp hpP
  rw [← hpP, (hf.isPathContinuous_integral_monotonePathRecursion.const_mul α).congr_ae hp hp₀ hae,
    isingEntropy_congr_ae hae]

/-- The selected minimizer does not change if a constant `c θ` is subtracted from each overlap
function `K θ`. -/
theorem IsSelectedMinimizer.sub_const (h : IsSelectedMinimizer ν f K α p₀)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {c : Θ → ℝ} (hc : Integrable c ν) :
    IsSelectedMinimizer ν f (fun θ r => K θ r - c θ) α p₀ := by
  have h1 {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (θ : Θ) :
      ∫ r in (0 : ℝ)..1, (K θ (p r) - c θ) = (∫ r in (0 : ℝ)..1, K θ (p r)) - c θ := by
    rw [intervalIntegral.integral_sub (hp.intervalIntegrable_comp ((continuousOn_overlapFunction
      hu.of_uncurry_left (hB θ) (hK θ)).mono (Icc_subset_Icc_left (by norm_num))))
        intervalIntegrable_const]
    simp
  have h2 {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
      ∫ θ, (∫ r in (0 : ℝ)..1, (K θ (p r) - c θ)) ∂ν =
        ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν - ∫ θ, c θ ∂ν := by
    simp only [h1 hp]
    exact integral_sub (integrable_integral_overlapFunction hu hB hK hp) hc
  refine ⟨h.isMonotonePath, h.add_isingEntropy_eq, fun p hp hpP => ?_, fun p hp hpP e => ?_⟩
  · rw [h2 hp, h2 h.isMonotonePath]
    exact sub_le_sub_right (h.integral_le p hp hpP) _
  · rw [h2 hp, h2 h.isMonotonePath] at e
    simp only [h1 hp, h1 h.isMonotonePath]
    exact (h.ae_eq p hp hpP (sub_left_injective e)).mono fun θ hθ => congrArg (· - c θ) hθ

/-- **Strengths that select a minimizer.** For each `δ > 0` with `δ B² < 1` there are measurable
strengths `v` with `|v - 1| ≤ δ B²`, such that a minimizer `p₀` is selected for the weak functions
`v θ u θ`. Their overlap functions are `v θ ² K θ`. There is no hypothesis on the number of
minimizers. -/
theorem IsIntegrableActivation.exists_strength_isSelectedMinimizer
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 ≤ α)
    {δ : ℝ} (hδ : 0 < δ) (hδB : δ * B ^ 2 < 1) :
    ∃ v : Θ → ℝ, Measurable v ∧ (∀ θ, |v θ - 1| ≤ δ * B ^ 2) ∧
      ∃ p₀, IsSelectedMinimizer ν f (fun θ r => v θ ^ 2 * K θ r) α p₀ := by
  let k (p : ℝ → ℝ) (θ : Θ) : ℝ := ∫ r in (0 : ℝ)..1, K θ (p r)
  have hkm {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) : Measurable (k p) :=
    measurable_integral_overlapFunction hu hK hp
  have hkB {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (θ : Θ) : |k p θ| ≤ B ^ 2 :=
    abs_integral_overlapFunction_le (hB θ) (hK θ) hp
  have hkL {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) : MemLp (k p) 2 ν :=
    .of_bound (hkm hp).aestronglyMeasurable (B ^ 2) (ae_of_all _ (hkB hp))
  -- the minimizer with the largest mean of the strictly convex function `k + δ k² / 2`
  obtain ⟨p₀, hp₀, hmin, hmax⟩ :=
    (hf.isPathContinuous_integral_monotonePathRecursion.const_mul α).exists_isMinimizer_forall_le
      ((isPathContinuous_integral_mul_comp_integral_overlapFunction (ν := ν) hu hB hK
        (integrable_const 1) (g := fun x => x + δ / 2 * x ^ 2) (by fun_prop)).const_mul (-1))
      (hf.coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath hα).symm
  have h0 (θ : Θ) : |δ * k p₀ θ| ≤ δ * B ^ 2 := by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hkB hp₀ θ) hδ.le
  have hv (θ : Θ) : √(1 + δ * k p₀ θ) ^ 2 = 1 + δ * k p₀ θ :=
    Real.sq_sqrt (by linarith [(abs_le.1 (h0 θ)).1])
  have key {p : ℝ → ℝ} (hp : IsMonotonePath 1 p)
      (hpP : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α) :=
    integral_add_mul_mul_le_and_ae_eq (μ := ν) (g := fun _ => 1) hδ (hkL hp) (hkL hp₀)
      (((hkL hp).integrable one_le_two).const_mul 1)
      (((hkL hp₀).integrable one_le_two).const_mul 1) (by
        simpa only [one_mul, neg_one_mul, neg_le_neg_iff] using hmax p hp hpP)
  refine ⟨fun θ => √(1 + δ * k p₀ θ), (((hkm hp₀).const_mul δ).const_add 1).sqrt, fun θ => ?_, p₀,
    hp₀, hmin, ?_, ?_⟩
  · refine le_trans ?_ (h0 θ)
    have h1 : √(1 + δ * k p₀ θ) - 1 = δ * k p₀ θ / (√(1 + δ * k p₀ θ) + 1) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hv θ
    rw [h1, abs_div]
    exact div_le_self (abs_nonneg _) (by
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.sqrt_nonneg (1 + δ * k p₀ θ)])
  · intro p hp hpP
    simpa only [intervalIntegral.integral_const_mul, hv] using (key hp hpP).1
  · intro p hp hpP e
    simp only [intervalIntegral.integral_const_mul, hv] at e ⊢
    exact ((key hp hpP).2 e).mono fun θ hθ => congrArg _ hθ

end SpinGlasses
