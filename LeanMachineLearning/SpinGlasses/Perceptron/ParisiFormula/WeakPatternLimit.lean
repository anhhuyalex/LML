/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CurriedDominatedConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The limit of the overlap for a positive fraction of weak patterns

Consider the Ising perceptron with random activation functions `f θ + ε u θ` for the types `θ` in
any probability space, where `f` is an integrable activation, `u` is bounded, and `f θ = 0` or `u θ
= 0` for each type. So for a small `ε` a positive fraction of the patterns has a weak activation
function. This file calculates the limit of `𝔼⟨∫ s θ K θ (R₁₂) dν(θ)⟩`, first for `N → ∞` and then
for `ε → 0`, where `K θ r` is the mean of `u θ X u θ Y` for two standard Gaussian variables with the
covariance `r`. The limit is the value of the same function at a minimizer `p₀` of the variational
problem for `f`.

The proof compares two expansions. The mean free energy is a convex function of the strength of the
weak patterns, and its derivative is the mean above up to `O(ε)`. The limit of the free energy has
an expansion of second order in `ε`. After a rescaling by `ε²` the functions converge pointwise, and
the derivatives of convex functions converge as well.

## Main results

* `SpinGlasses.tendsto_integral_overlap_weak_patterns`: the limit, if one minimizer `p₀` determines
  the second-order term for all strengths of the weak patterns.
* `SpinGlasses.tendsto_setIntegral_overlap_weak_patterns_of_forall_eq`: the mean overlap function of
  a set of types, if it has the same value at all minimizers.
* `SpinGlasses.tendsto_integral_overlap_weak_patterns_of_forall_eq`: the case of one weak type.
* `SpinGlasses.exists_isMinimizer_tendsto_integral_overlap_weak_patterns`: the case `s = 1`. No
  hypothesis on the minimizers is necessary, and the limit is the largest value of the function
  among all minimizers.
* `SpinGlasses.exists_isMinimizer_ae_integral_eq_of_tendsto`: the converse. If the means of the
  overlap functions have limits that do not depend on the strengths of the weak types, then these
  limits are the values at one minimizer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Asymptotics

namespace SpinGlasses

open scoped IsingPerturbation

/-- A rescaled convex function minus an affine function is convex. -/
private theorem convexOn_rescaled {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ univ Φ) {n : ℝ} (hn : 0 ≤ n)
    (ε b c d : ℝ) {D : Set ℝ} (hD : Convex ℝ D) :
    ConvexOn ℝ D fun y => (n * Φ (ε * (y - 1)) - b - ε * (c + (y - 1) * d)) / ε ^ 2 := by
  refine ⟨hD, fun x _ y _ a a' ha ha' haa => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hΦ.2 (mem_univ (ε * (x - 1))) (mem_univ (ε * (y - 1)))
    ha ha' haa) hn
  obtain rfl : a' = 1 - a := by linarith
  simp only [smul_eq_mul] at h ⊢
  rw [show ε * (a * x + (1 - a) * y - 1) = a * (ε * (x - 1)) + (1 - a) * (ε * (y - 1)) by ring,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)

/-- The derivative at `1` of the function of `convexOn_rescaled`. -/
private theorem hasDerivAt_rescaled {Φ : ℝ → ℝ} {Φ' : ℝ} (hΦ : HasDerivAt Φ Φ' 0)
    (n ε b c d : ℝ) :
    HasDerivAt (fun y => (n * Φ (ε * (y - 1)) - b - ε * (c + (y - 1) * d)) / ε ^ 2)
      ((n * (Φ' * ε) - ε * d) / ε ^ 2) 1 := by
  have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
  have h2 : HasDerivAt (fun y => Φ (ε * (y - 1))) (Φ' * ε) 1 :=
    HasDerivAt.comp (h₂ := Φ) 1 (by simpa using hΦ) (by simpa using h1.const_mul ε)
  simpa using (((h2.const_mul n).sub_const b).sub
    (((h1.mul_const d).const_add c).const_mul ε)).div_const (ε ^ 2)

/-- **From the derivatives to the overlap.** Let `D` be equal to `c + ε X` up to `C ε²`, and let the
derivative `(r ε D - ε α c) / ε²` of the rescaled free energy converge to `α ℓ`, where `r → α` and
`(r - α) / ε → 0`. Then `X → ℓ`. -/
private theorem tendsto_of_tendsto_rescaled_deriv {ι : Type*} {l : Filter ι} {ε r D X : ι → ℝ}
    {α c C ℓ : ℝ} (hα : α ≠ 0) (hε : Tendsto ε l (𝓝 0)) (hε0 : ∀ᶠ i in l, ε i ≠ 0)
    (hr : Tendsto r l (𝓝 α)) (hrε : Tendsto (fun i => (r i - α) / ε i) l (𝓝 0))
    (hX : ∀ᶠ i in l, |D i - (c + ε i * X i)| ≤ C * ε i ^ 2)
    (hD : Tendsto (fun i => (r i * (ε i * D i) - ε i * (α * c)) / ε i ^ 2) l (𝓝 (α * ℓ))) :
    Tendsto X l (𝓝 ℓ) := by
  have h1 := (hD.sub (hrε.mul_const c)).div hr hα
  rw [zero_mul, sub_zero, mul_div_cancel_left₀ _ hα] at h1
  have h2 : Tendsto (fun i => (D i - (c + ε i * X i)) / ε i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hε.abs.const_mul C)
    filter_upwards [hX, hε0] with i h h0
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 h0)]
    rw [mul_assoc, abs_mul_abs_self, ← sq]
    exact h
  refine (sub_zero ℓ ▸ h1.sub h2).congr' ?_
  filter_upwards [hε0, hr.eventually_ne hα] with i h0 h0'
  simp only [Pi.div_apply]
  field_simp
  ring

/-- The product of an integrable function and a function with values in `[-1, 1]`. -/
private theorem integrable_mul_of_abs_le_one {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {s A : Θ → ℝ} (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1) (hA : Integrable A ν) :
    Integrable (fun θ => s θ * A θ) ν :=
  hA.bdd_mul (c := 1) hsm.aestronglyMeasurable (ae_of_all _ hs)

/-- The derivative at `1` of the mean of `(1 + (y - 1) s)² A` over the types. -/
private theorem hasDerivAt_integral_sq_mul {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {s A : Θ → ℝ} (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1) (hA : Integrable A ν) :
    HasDerivAt (fun y : ℝ => ∫ θ, (1 + (y - 1) * s θ) ^ 2 * A θ ∂ν) (2 * ∫ θ, s θ * A θ ∂ν) 1 := by
  have h1 := integrable_mul_of_abs_le_one hsm hs hA
  have h2 := integrable_mul_of_abs_le_one hsm hs h1
  have e (y : ℝ) : ∫ θ, (1 + (y - 1) * s θ) ^ 2 * A θ ∂ν = ∫ θ, A θ ∂ν +
      (y - 1) * (2 * ∫ θ, s θ * A θ ∂ν) + (y - 1) ^ 2 * ∫ θ, s θ * (s θ * A θ) ∂ν := by
    have h3 : Integrable (fun θ => A θ + (y - 1) * (2 * (s θ * A θ))) ν :=
      hA.add ((h1.const_mul 2).const_mul _)
    simp only [← integral_const_mul]
    rw [← integral_add hA ((h1.const_mul 2).const_mul _), ← integral_add h3 (h2.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun θ => by ring)
  simp only [e]
  have h4 : HasDerivAt (fun y : ℝ => y - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
  have h5 : HasDerivAt (fun y : ℝ => (y - 1) ^ 2 * ∫ θ, s θ * (s θ * A θ) ∂ν) 0 1 := by
    simpa using (h4.fun_pow 2).mul_const (∫ θ, s θ * (s θ * A θ) ∂ν)
  exact (((h4.mul_const _).const_add _).fun_add h5).congr_deriv (by ring)

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f u K : Θ → ℝ → ℝ} {s : Θ → ℝ} {B α : ℝ}

/-- The second-order term of the variational value, if the weak functions are multiplied by the
factors `1 + (y - 1) s θ`, and if the minimizer `p₀` determines this term. -/
private theorem tendsto_randomPerceptronParisiValue_rescaled
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s)
    (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {p₀ : ℝ → ℝ}
    (hp₀ : IsMonotonePath 1 p₀)
    (hmin : ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
      randomPerceptronParisiValue ν f α) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2)
    (hmax : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α →
      ∫ θ, (1 + (y - 1) * s θ) ^ 2 * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν ≤
        ∫ θ, (1 + (y - 1) * s θ) ^ 2 * (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν) :
    Tendsto (fun ε => (randomPerceptronParisiValue ν
        (fun θ x => f θ x + ε * ((1 + (y - 1) * s θ) * u θ x)) α -
          randomPerceptronParisiValue ν f α -
            ε * (α * ∫ θ, (1 + (y - 1) * s θ) * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν)) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (α / 2 * ∫ θ, (1 + (y - 1) * s θ) ^ 2 * ((∫ x, u θ x ^ 2 ∂gaussianReal 0 1) -
        ∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν)) := by
  have hc (θ : Θ) : |1 + (y - 1) * s θ| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    have h1 : |y - 1| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith [mul_le_of_le_one_left (abs_nonneg (s θ)) h1, hs θ]
  obtain ⟨p, hp, hpP, hle, h⟩ := exists_isMinimizer_tendsto_randomPerceptronParisiValue_sub_div
    (ν := ν) (u := fun θ x => (1 + (y - 1) * s θ) * u θ x)
    (K := fun θ r => (1 + (y - 1) * s θ) ^ 2 * K θ r) (B := 2 * B) hf
    (fun θ => (hfu θ).imp_right fun h => by funext x; simp [h])
    ((((hsm.comp measurable_fst).const_mul (y - 1)).const_add 1).mul hu)
    (fun θ x => (abs_mul _ _).trans_le (mul_le_mul (hc θ) (hB θ x) (abs_nonneg _) two_pos.le))
    (fun θ r hr => by
      rw [← hK θ r hr, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)) hα
  simp only [intervalIntegral.integral_const_mul, mul_pow, integral_const_mul] at hle h
  have hi {g : Θ → ℝ} (hg : Integrable g ν) :
      Integrable (fun θ => (1 + (y - 1) * s θ) ^ 2 * g θ) ν :=
    hg.bdd_mul (c := 2 ^ 2) (((hsm.const_mul (y - 1)).const_add 1).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun θ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hc θ) 2)
  rw [(hmax p hp hpP).antisymm (hle p₀ hp₀ hmin), ← integral_sub (hi (integrable_integral_pow hu hB
    2)) (hi (integrable_integral_overlapFunction hu hB hK hp₀))] at h
  simpa only [mul_sub] using h

/-- The rescaled mean free energy converges pointwise, first for `N → ∞` and then for `ε → 0`. -/
private theorem tendsto_rescaled_isingPatternFreeEnergy
    (hf : IsIntegrableActivation ν f) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {y L : ℝ}
    (hL : Tendsto (fun ε => (randomPerceptronParisiValue ν
        (fun θ x => f θ x + ε * ((1 + (y - 1) * s θ) * u θ x)) α -
          randomPerceptronParisiValue ν f α -
            ε * (α * ∫ θ, (1 + (y - 1) * s θ) * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν)) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 L)) :
    Tendsto (fun q : ℝ × ℕ => ((q.2 : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[q.2, fun θ x =>
          f θ x + q.1 * u θ x + q.1 * (y - 1) * (s θ * u θ x)] x
            ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]) -
        randomPerceptronParisiValue ν f α - q.1 * (α * (∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν) +
          (y - 1) * (α * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν))) / q.1 ^ 2)
      ((𝓝[≠] 0).curry atTop) (𝓝 L) := by
  have h1 (ε : ℝ) := (hf.add_const_mul (g := fun θ x => (1 + (y - 1) * s θ) * u θ x)
    ((((hsm.comp measurable_fst).const_mul (y - 1)).const_add 1).mul hu)
    (B := (1 + |y - 1|) * B) (fun θ x => (abs_mul _ _).trans_le (mul_le_mul
      ((abs_add_le _ _).trans (by
        rw [abs_one, abs_mul]
        exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (hs θ)) 1))
      (hB θ x) (abs_nonneg _) (by positivity))) ε).tendsto_integral_isingPatternFreeEnergy hα.le hM
  have h2 : α * ∫ θ, (1 + (y - 1) * s θ) * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν =
      α * (∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν) +
        (y - 1) * (α * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν) := by
    simp only [add_mul, one_mul, mul_assoc]
    have h3 : Integrable (fun θ => ∫ x, u θ x ∂gaussianReal 0 1) ν := by
      simpa only [pow_one] using integrable_integral_pow hu hB 1
    rw [integral_add h3 ((integrable_mul_of_abs_le_one hsm hs h3).const_mul _), integral_const_mul]
    ring
  rw [h2] at hL
  have h3 (ε : ℝ) (θ : Θ) (x : ℝ) : f θ x + ε * u θ x + ε * (y - 1) * (s θ * u θ x) =
      f θ x + ε * ((1 + (y - 1) * s θ) * u θ x) := by ring
  simp only [h3]
  -- the constants are written out, since finding them from the goal is very expensive
  have h4 (ε : ℝ) := (((h1 ε).sub_const (randomPerceptronParisiValue ν f α)).sub_const
    (ε * (α * (∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν) +
      (y - 1) * (α * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν)))).div_const (ε ^ 2)
  exact Tendsto.curry_nhds (.of_forall h4) hL

/-- **The overlap for a positive fraction of weak patterns.** Let `p₀` be a minimizer of the
variational problem for `f`. Suppose that, for all `y ∈ (0, 2)`, no minimizer `p` for `f` has a
larger value of `∑ θ, ν θ (1 + (y - 1) s θ)² ∫ K θ (p(r)) dr`. Then the mean of
`∑ θ, ν θ s θ K θ (R₁₂)` for two replicas of the model with the activation functions `f + ε u`
converges to its value at the path `p₀`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_overlap_weak_patterns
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
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[q.2, σ, σ'] ∂ν
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (∫ θ, s θ * (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν)) := by
  have hsu : Measurable (uncurry fun θ x => s θ * u θ x) := (hsm.comp measurable_fst).mul hu
  have hsi : Integrable (uncurry fun θ x => s θ * u θ x) (ν.prod (gaussianReal 0 1)) :=
    .of_bound hsu.aestronglyMeasurable B (ae_of_all _ fun z => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hs z.1)).trans (hB z.1 z.2)))
  have hM' : Tendsto (fun N : ℕ => ((M N + 1 : ℕ) : ℝ) / N) atTop (𝓝 α) := by
    simpa [add_div] using hM.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose! D hD hDX using fun (q : ℝ × ℕ) (hq : q.2 ≠ 0) =>
    exists_hasDerivAt_integral_isingPatternFreeEnergy_weak (ν := ν) hq hf.measurable hf.integrable
      hfu hu hB hsm hs hK (M q.2) q.1
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have hN0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.2 ≠ 0 :=
    (tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)
  have hε0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.1 ≠ 0 :=
    (tendsto_fst.mono_left hle).eventually eventually_mem_nhdsWithin
  set c₁ := ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν
  set A : Θ → ℝ := fun θ => (∫ x, u θ x ^ 2 ∂gaussianReal 0 1) - ∫ r in (0 : ℝ)..1, K θ (p₀ r)
  have hi1 := integrable_integral_pow (ν := ν) hu hB 2
  have hi2 := integrable_integral_overlapFunction (ν := ν) hu hB hK hp₀
  have hg := (hasDerivAt_integral_sq_mul (A := A) hsm hs (hi1.sub hi2)).const_mul (α / 2)
  have h1 := tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (l := (𝓝[≠] (0 : ℝ)).curry atTop)
    (a := 0) (b := 2) (x := 1) (by norm_num) (hN0.mono fun q hq => convexOn_rescaled
      (convexOn_integral_isingPatternFreeEnergy_add_mul (ν := ν) (N := q.2) hq
        (hf.add_const_mul hu hB q.1).integrable hsi (M q.2 + 1)) (inv_nonneg.2 q.2.cast_nonneg)
          q.1 _ _ _ (convex_Ioo 0 2))
    (hN0.mono fun q hq => hasDerivAt_rescaled (hD q hq) _ _ _ _ _)
    (fun y hy => tendsto_rescaled_isingPatternFreeEnergy hf hu hB hsm hs hα hM'
      (tendsto_randomPerceptronParisiValue_rescaled hf hfu hu hB hsm hs hK hα hp₀ hmin hy
        (hmax y hy))) hg.differentiableAt
  rw [hg.deriv, show α / 2 * (2 * ∫ θ, s θ * A θ ∂ν) = α * ∫ θ, s θ * A θ ∂ν by ring] at h1
  have hrε : Tendsto (fun q : ℝ × ℕ => (((M q.2 + 1 : ℕ) : ℝ) / q.2 - α) / q.1)
      ((𝓝[≠] 0).curry atTop) (𝓝 0) :=
    Tendsto.curry_nhds (F := fun ε N => (((M N + 1 : ℕ) : ℝ) / N - α) / ε) (G := fun _ => 0)
      (.of_forall fun ε => by simpa using (hM'.sub_const α).div_const ε) tendsto_const_nhds
  have h2 := tendsto_of_tendsto_rescaled_deriv (D := D) hα.ne'
    ((tendsto_fst.mono_left hle).mono_right nhdsWithin_le_nhds) hε0
    (hM'.comp (tendsto_snd.mono_left hle)) hrε (hN0.mono hDX) (h1.congr fun q => by
      simp only [Function.comp_apply, Nat.cast_add_one]
      ring)
  have h3 := h2.const_sub (∫ θ, s θ * ∫ x, u θ x ^ 2 ∂gaussianReal 0 1 ∂ν)
  simp only [sub_sub_cancel] at h3
  convert h3 using 2
  simp only [A, mul_sub]
  rw [integral_sub (integrable_mul_of_abs_le_one hsm hs hi1)
    (integrable_mul_of_abs_le_one hsm hs hi2), sub_sub_cancel]

/-- **The largest mean of the overlap function among the minimizers.** Among the minimizers of the
variational problem for `f` there is a minimizer `p₀` with the largest value of
`∑ θ, ν θ ∫ K θ (p(r)) dr`. The mean of `∑ θ, ν θ K θ (R₁₂)` for two replicas of the model with the
activation functions `f + ε u` converges to this value, first for `N → ∞` and then for `ε → 0`. -/
theorem exists_isMinimizer_tendsto_integral_overlap_weak_patterns
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∃ p₀, IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      (∀ p, IsMonotonePath 1 p →
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
          randomPerceptronParisiValue ν f α →
        ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν ≤ ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν) ∧
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', ∫ θ, K θ overlap[q.2, σ, σ'] ∂ν
          ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
          ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
          ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
        (𝓝 (∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν)) := by
  obtain ⟨p₀, hp₀, hmin, hmax, -⟩ := exists_isMinimizer_tendsto_randomPerceptronParisiValue_sub_div
    (ν := ν) hf hfu hu hB hK hα
  refine ⟨p₀, hp₀, hmin, hmax, ?_⟩
  simpa only [one_mul] using tendsto_integral_overlap_weak_patterns (ν := ν) (s := fun _ => 1) hf
    hfu hu hB measurable_const (by simp) hK hα hM hp₀ hmin fun y _ p hp hpP => by
      simp only [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hmax p hp hpP) (sq_nonneg _)

/-- **The overlap functions of a set of types.** Let `A` be a measurable set of types, and assume
that all minimizers `p` of the variational problem for `f` have the same value `k` of
`∫ θ in A, ∫ K θ (p(r)) dr ∂ν`. Then the mean of `∫ θ in A, K θ (R₁₂) ∂ν` for two replicas of the
model with the activation functions `f + ε u` converges to `k`, first for `N → ∞` and then for
`ε → 0`. -/
theorem tendsto_setIntegral_overlap_weak_patterns_of_forall_eq
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {A : Set Θ}
    (hA : MeasurableSet A) {k : ℝ}
    (h : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → ∫ θ in A, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν = k) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', ∫ θ in A, K θ overlap[q.2, σ, σ'] ∂ν
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 k) := by
  obtain ⟨p₀, hp₀, hmin, hmax, -⟩ := exists_isMinimizer_tendsto_randomPerceptronParisiValue_sub_div
    (ν := ν) hf hfu hu hB hK hα
  -- the mean of a function of the type over the set `A`
  let s : Θ → ℝ := A.indicator fun _ => 1
  have hsm : Measurable s := measurable_const.indicator hA
  have hs1 (θ : Θ) : s θ = 0 ∨ s θ = 1 := by
    by_cases hθ : θ ∈ A <;> simp [s, hθ]
  have hs2 (θ : Θ) : |s θ| ≤ 1 := by rcases hs1 θ with h | h <;> simp [h]
  have hs (g : Θ → ℝ) : ∫ θ, s θ * g θ ∂ν = ∫ θ in A, g θ ∂ν := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases hθ : θ ∈ A <;> simp [s, hθ]
  have hsq (y : ℝ) {g : Θ → ℝ} (hg : Integrable g ν) : ∫ θ, (1 + (y - 1) * s θ) ^ 2 * g θ ∂ν =
      ∫ θ, g θ ∂ν + (y ^ 2 - 1) * ∫ θ in A, g θ ∂ν := by
    rw [← hs g, ← integral_const_mul,
      ← integral_add hg ((integrable_mul_of_abs_le_one hsm hs2 hg).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    rcases hs1 θ with h | h <;> simp only [h] <;> ring
  have h1 := tendsto_integral_overlap_weak_patterns (ν := ν) (s := s) hf hfu hu hB hsm hs2 hK hα hM
    hp₀ hmin fun y _ p hp hpP => by
      rw [hsq y (integrable_integral_overlapFunction hu hB hK hp),
        hsq y (integrable_integral_overlapFunction hu hB hK hp₀), h p hp hpP, h p₀ hp₀ hmin]
      exact add_le_add_left (hmax p hp hpP) _
  simpa only [hs, h p₀ hp₀ hmin] using h1

/-- **The overlap function of one weak type.** Let `i` be a type of positive probability, and assume
that all minimizers `p` of the variational problem for `f` have the same value `k` of
`∫ K i (p(r)) dr`. Then the mean of `K i (R₁₂)` for two replicas of the model with the activation
functions `f + ε u` converges to `k`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_overlap_weak_patterns_of_forall_eq [MeasurableSingletonClass Θ]
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {i : Θ} (hi : ν.real {i} ≠ 0) {k : ℝ}
    (h : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → ∫ r in (0 : ℝ)..1, K i (p r) = k) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', K i overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 k) := by
  have h1 := tendsto_setIntegral_overlap_weak_patterns_of_forall_eq hf hfu hu hB hK hα hM
    (measurableSet_singleton i) (k := ν.real {i} * k) fun p hp hpP => by
      rw [integral_singleton, h p hp hpP, smul_eq_mul]
  simp only [integral_singleton, smul_eq_mul, integral_const_mul] at h1
  simpa [hi] using h1.const_mul (ν.real {i})⁻¹

/-- The Gibbs averages of the overlap functions are integrable functions of the type, they are
bounded by `B ^ 2`, and their mean is the Gibbs average of the mean overlap function. -/
private theorem integrable_and_abs_le_and_integral_overlapFunction {N : ℕ}
    (hf : Measurable (uncurry f)) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (M : ℕ) :
    Integrable (fun θ => ∫ x, ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂typedGibbs[N, f, x]
        ∂typedGibbs[N, f, x] ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) ν ∧
      (∀ θ, |∫ x, ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂typedGibbs[N, f, x]
        ∂typedGibbs[N, f, x] ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])| ≤ B ^ 2) ∧
      ∫ x, ∫ σ, ∫ σ', ∫ θ, K θ overlap[N, σ, σ'] ∂ν ∂typedGibbs[N, f, x]
        ∂typedGibbs[N, f, x] ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ θ, ∫ x, ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂typedGibbs[N, f, x]
        ∂typedGibbs[N, f, x] ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∂ν := by
  have h (σ σ' : Fin N → ℤˣ) : Integrable (fun θ => K θ overlap[N, σ, σ']) ν := by
    simpa only [one_mul] using integrable_mul_overlapFunction (s := fun _ => 1) hu hB hK
      measurable_const (by simp) (overlap_mem_Icc σ σ')
  refine ⟨(integrable_uncurry_integral_integral_typedGibbs hf h M).integral_prod_right,
    fun θ => ?_, integral_typedGibbs_integral_eq hf ν h M⟩
  exact abs_integral_le_of_forall_abs_le _ fun x => abs_integral_le_of_forall_abs_le _ fun σ =>
    abs_integral_le_of_forall_abs_le _ fun σ' =>
    abs_overlapFunction_le (hB θ) (hK θ) (overlap_mem_Icc σ σ')

/-- If the means of the overlap functions have limits `k θ` for almost every type `θ`, then `k` is
integrable, and its mean is the largest mean of the overlap functions among the minimizers. -/
private theorem exists_isMinimizer_integral_eq_of_tendsto
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {k : Θ → ℝ}
    (h : ∀ᵐ θ ∂ν, Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', K θ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (k θ))) :
    Integrable k ν ∧ ∃ p₀, IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      (∀ p, IsMonotonePath 1 p →
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
          randomPerceptronParisiValue ν f α →
        ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν ≤ ∫ θ, k θ ∂ν) ∧
      ∫ θ, (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν = ∫ θ, k θ ∂ν := by
  have hneBot : ((𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun hbot => ?_⟩
    have h1 : ∀ᶠ _ : ℝ × ℕ in (𝓝[≠] 0).curry atTop, False := by rw [hbot]; exact eventually_bot
    obtain ⟨_, h2⟩ := (eventually_curry_iff.1 h1).exists
    exact h2.exists.elim fun _ h => h
  obtain ⟨p₀, hp₀, hmin, hmax, hlim⟩ := exists_isMinimizer_tendsto_integral_overlap_weak_patterns
    (ν := ν) hf hfu hu hB hK hα hM
  have hF (ε : ℝ) (N : ℕ) := integrable_and_abs_le_and_integral_overlapFunction (ν := ν) (N := N)
    (hf.add_const_mul hu hB ε).measurable hu hB hK (M N)
  have hkm : AEMeasurable k ν :=
    aemeasurable_of_tendsto_curry (fun ε N => (hF ε N).1.aemeasurable) h
  have hkb : ∀ᵐ θ ∂ν, ‖k θ‖ ≤ B ^ 2 := h.mono fun θ h =>
    le_of_tendsto h.norm (.of_forall fun q => (hF q.1 q.2).2.1 θ)
  have hlim' := tendsto_integral_curry_of_dominated_convergence (fun _ => B ^ 2)
    (fun ε N => (hF ε N).1.aestronglyMeasurable) hkm.aestronglyMeasurable (integrable_const _)
    (fun ε N => ae_of_all _ (hF ε N).2.1) h
  have e := tendsto_nhds_unique hlim (hlim'.congr fun q => (hF q.1 q.2).2.2.symm)
  exact ⟨.of_bound hkm.aestronglyMeasurable _ hkb, p₀, hp₀, hmin,
    fun p hp hpP => (hmax p hp hpP).trans_eq e, e⟩

omit [IsProbabilityMeasure ν] in
/-- Let the mean of `w` be zero, and let the weighted mean of `w` be nonpositive for all weights
with the values `1` and `1 / 4`. Then `w` is zero almost everywhere. -/
private theorem ae_eq_zero_of_forall_integral_sq_mul_le {w : Θ → ℝ} (hw : Integrable w ν)
    (h0 : ∫ θ, w θ ∂ν = 0) (h : ∀ s : Θ → ℝ, Measurable s → (∀ θ, s θ = 1 ∨ s θ = 1 / 2) →
      ∫ θ, s θ ^ 2 * w θ ∂ν ≤ 0) : w =ᵐ[ν] 0 := by
  classical
  -- the weight is `1` on the set on which `w` is positive
  let A : Set Θ := {θ | 0 < hw.aestronglyMeasurable.mk w θ}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h1 := h (A.piecewise (fun _ => 1) fun _ => 1 / 2) (measurable_const.piecewise hA
    measurable_const) fun θ => by by_cases hθ : θ ∈ A <;> simp [hθ]
  have h2 : ∫ θ, A.piecewise (fun _ => (1 : ℝ)) (fun _ => 1 / 2) θ ^ 2 * w θ ∂ν =
      ∫ θ, 1 / 4 * w θ + 3 / 4 * max (w θ) 0 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hw.aestronglyMeasurable.ae_eq_mk] with θ e
    by_cases hθ : θ ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hθ, max_eq_left (e ▸ le_of_lt hθ)]
      ring
    · rw [Set.piecewise_eq_of_notMem _ _ _ hθ, max_eq_right (e ▸ not_lt.1 hθ)]
      ring
  have h3 : ∫ θ, max (w θ) 0 ∂ν ≤ 0 := by
    rw [h2, integral_add (hw.const_mul _) (hw.pos_part.const_mul _)] at h1
    simp only [integral_const_mul, h0] at h1
    linarith
  have h4 : (fun θ => max (w θ) 0) =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg
    (fun _ => le_max_right _ _) hw.pos_part).1 (h3.antisymm (integral_nonneg fun _ =>
      le_max_right _ _))
  have h5 : 0 ≤ᵐ[ν] fun θ => -w θ := h4.mono fun θ h => neg_nonneg.2 (max_eq_right_iff.1 h)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h5 hw.neg).1 (by
    rw [integral_neg, h0, neg_zero])] with θ h
  exact neg_eq_zero.1 h

/-- **The limits of the means of the overlap functions are the values at one minimizer.** Suppose
that, for all measurable strengths `v` with values in `(0, 1]` and almost every type `θ`, the means
of `K θ (R₁₂)` for the activation functions `f θ + ε v θ u θ` have limits `k θ` that do not depend
on `v`. Then there is one minimizer `p₀` of the variational problem for `f` with
`∫ K θ (p₀(r)) dr = k θ` for almost every type `θ`, so for each type of positive probability. The
minimizer need not be unique. -/
theorem exists_isMinimizer_ae_integral_eq_of_tendsto
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {k : Θ → ℝ}
    (h : ∀ v : Θ → ℝ, Measurable v → (∀ θ, v θ ∈ Ioc 0 1) → ∀ᵐ θ ∂ν,
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', K θ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (k θ))) :
    ∃ p₀, IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      ∀ᵐ θ ∂ν, ∫ r in (0 : ℝ)..1, K θ (p₀ r) = k θ := by
  have key (v : Θ → ℝ) (hvm : Measurable v) (hv : ∀ θ, v θ ∈ Ioc 0 1) :=
    exists_isMinimizer_integral_eq_of_tendsto (u := fun θ x => v θ * u θ x)
      (K := fun θ r => v θ ^ 2 * K θ r) (k := fun θ => v θ ^ 2 * k θ) hf
      (fun θ => (hfu θ).imp_right fun h => by funext x; simp [h])
      ((hvm.comp measurable_fst).mul hu) (fun θ x => by
        rw [abs_mul, abs_of_pos (hv θ).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hv θ).2).trans (hB θ x))
      (fun θ r hr => by
        rw [← hK θ r hr, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)) hα hM
      ((h v hvm hv).mono fun θ h => by
        simpa only [integral_const_mul] using h.const_mul (v θ ^ 2))
  simp only [intervalIntegral.integral_const_mul] at key
  obtain ⟨hk, p₀, hp₀, hmin, -, he⟩ := key (fun _ => 1) measurable_const (by simp)
  simp only [one_pow, one_mul] at hk he
  have hi := integrable_integral_overlapFunction (ν := ν) hu hB hK hp₀
  refine ⟨p₀, hp₀, hmin, (ae_eq_zero_of_forall_integral_sq_mul_le (hi.sub hk) ?_
    fun s hsm hs => ?_).mono fun θ h => sub_eq_zero.1 h⟩
  · exact (integral_sub hi hk).trans (sub_eq_zero.2 he)
  · have hs' (θ : Θ) : s θ ∈ Ioc 0 1 := by rcases hs θ with h | h <;> norm_num [h]
    obtain ⟨-, -, -, -, h1, -⟩ := key s hsm hs'
    have hs2 {g : Θ → ℝ} (hg : Integrable g ν) : Integrable (fun θ => s θ ^ 2 * g θ) ν :=
      hg.bdd_mul (c := 1) (hsm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hs' θ).1.le (hs' θ).2)
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub (hs2 hi) (hs2 hk)]
    exact sub_nonpos.2 (h1 p₀ hp₀ hmin)

end SpinGlasses
