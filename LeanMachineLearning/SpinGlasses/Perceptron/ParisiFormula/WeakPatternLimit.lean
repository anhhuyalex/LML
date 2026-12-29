/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula

/-!
# The limit of the overlap for a positive fraction of weak patterns

Consider the Ising perceptron with random activation functions `f θ + ε u θ` for finitely many types
`θ`, where `f θ` has linear growth, `u θ` is bounded, and `f θ = 0` or `u θ = 0` for each type. So
for a small `ε` a positive fraction of the patterns has a weak activation function. This file
calculates the limit of `𝔼⟨∑ θ, ν θ s θ K θ (R₁₂)⟩`, first for `N → ∞` and then for `ε → 0`, where
`K θ r` is the mean of `u θ X u θ Y` for two standard Gaussian variables with the covariance `r`.
The limit is the value of the same function at a minimizer `p₀` of the variational problem for `f`.

The proof compares two expansions. The mean free energy is a convex function of the strength of the
weak patterns, and its derivative is the mean above up to `O(ε)`. The limit of the free energy has
an expansion of second order in `ε`. After a rescaling by `ε²` the functions converge pointwise, and
the derivatives of convex functions converge as well.

## Main results

* `SpinGlasses.tendsto_integral_overlap_weak_patterns`: the limit, if one minimizer `p₀` determines
  the second-order term for all strengths of the weak patterns.
* `SpinGlasses.tendsto_integral_overlap_weak_patterns_of_forall_eq`: the overlap function of one
  weak type, if it has the same mean at all minimizers.
* `SpinGlasses.exists_isMinimizer_tendsto_integral_overlap_weak_patterns`: the case `s = 1`. No
  hypothesis on the minimizers is necessary, and the limit is the largest value of the function
  among all minimizers.
* `SpinGlasses.exists_isMinimizer_forall_integral_eq_of_tendsto`: the converse. If the means of the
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

/-- The derivative at `1` of the mean of `(1 + (y - 1) s)² A` over finitely many types. -/
private theorem hasDerivAt_integral_sq_mul {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {ν : Measure Θ} [IsFiniteMeasure ν] (s A : Θ → ℝ) :
    HasDerivAt (fun y : ℝ => ∫ θ, (1 + (y - 1) * s θ) ^ 2 * A θ ∂ν) (2 * ∫ θ, s θ * A θ ∂ν) 1 := by
  have := Fintype.ofFinite Θ
  rw [← integral_const_mul]
  simp only [integral_fintype .of_finite]
  refine .fun_sum fun θ _ => ?_
  have h := (((((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const (s θ)).const_add 1).pow 2).mul_const
    (A θ)
  simpa [mul_assoc] using h.const_mul (ν.real {θ})

variable {Θ : Type*} [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν] {f u K : Θ → ℝ → ℝ} {s : Θ → ℝ} {B α : ℝ}

/-- The second-order term of the variational value, if the weak functions are multiplied by the
factors `1 + (y - 1) s θ`, and if the minimizer `p₀` determines this term. -/
private theorem tendsto_randomPerceptronParisiValue_rescaled
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hs : ∀ θ, |s θ| ≤ 1)
    (hKc : ∀ θ, Continuous (K θ))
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
    (fun θ => (hfu θ).imp_right fun h => by funext x; simp [h]) (fun θ => (hu θ).const_mul _)
    (fun θ x => (abs_mul _ _).trans_le (mul_le_mul (hc θ) (hB θ x) (abs_nonneg _) two_pos.le))
    (fun θ => (hKc θ).const_mul _) (fun θ r hr => by
      rw [← hK θ r hr, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)) hα
  simp only [intervalIntegral.integral_const_mul, mul_pow, integral_const_mul] at hle h
  rw [(hmax p hp hpP).antisymm (hle p₀ hp₀ hmin), ← integral_sub .of_finite .of_finite] at h
  simpa only [mul_sub] using h

/-- The rescaled mean free energy converges pointwise, first for `N → ∞` and then for `ε → 0`. -/
private theorem tendsto_rescaled_isingPatternFreeEnergy
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hu : ∀ θ, u θ ∈ measurableLinearGrowth) (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {y L : ℝ}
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
  have h1 (ε : ℝ) := (IsIntegrableActivation.of_finite (ν := ν) (f := fun θ x =>
    f θ x + ε * ((1 + (y - 1) * s θ) * u θ x)) fun θ => add_mem (hf θ) (Submodule.smul_mem _ ε
      (Submodule.smul_mem _ (1 + (y - 1) * s θ) (hu θ)))).tendsto_integral_isingPatternFreeEnergy
        hα.le hM
  have h2 : α * ∫ θ, (1 + (y - 1) * s θ) * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν =
      α * (∫ θ, ∫ x, u θ x ∂gaussianReal 0 1 ∂ν) +
        (y - 1) * (α * ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν) := by
    simp only [add_mul, one_mul, mul_assoc]
    rw [integral_add .of_finite .of_finite, integral_const_mul]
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
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hs : ∀ θ, |s θ| ≤ 1)
    (hKc : ∀ θ, Continuous (K θ))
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
  have hu' (θ : Θ) : u θ ∈ measurableLinearGrowth :=
    ⟨hu θ, isBigO_one_add_abs_of_forall_abs_le (hB θ)⟩
  have hfε (ε : ℝ) (θ : Θ) : (fun x => f θ x + ε * u θ x) ∈ measurableLinearGrowth :=
    add_mem (hf θ) (Submodule.smul_mem _ ε (hu' θ))
  have hM' : Tendsto (fun N : ℕ => ((M N + 1 : ℕ) : ℝ) / N) atTop (𝓝 α) := by
    simpa [add_div] using hM.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose! D hD hDX using fun (q : ℝ × ℕ) (hq : q.2 ≠ 0) =>
    exists_hasDerivAt_integral_isingPatternFreeEnergy_weak (ν := ν) hq hf hfu hu hB hs hK (M q.2)
      q.1
  have hle : (𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ 𝓝[≠] 0 ×ˢ atTop := curry_le_prod
  have hN0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.2 ≠ 0 :=
    (tendsto_snd.mono_left hle).eventually (eventually_ne_atTop 0)
  have hε0 : ∀ᶠ q : ℝ × ℕ in (𝓝[≠] 0).curry atTop, q.1 ≠ 0 :=
    (tendsto_fst.mono_left hle).eventually eventually_mem_nhdsWithin
  set c₁ := ∫ θ, s θ * ∫ x, u θ x ∂gaussianReal 0 1 ∂ν
  set A : Θ → ℝ := fun θ => (∫ x, u θ x ^ 2 ∂gaussianReal 0 1) - ∫ r in (0 : ℝ)..1, K θ (p₀ r)
  have hg := (hasDerivAt_integral_sq_mul (ν := ν) s A).const_mul (α / 2)
  have h1 := tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (l := (𝓝[≠] (0 : ℝ)).curry atTop)
    (a := 0) (b := 2) (x := 1) (by norm_num) (hN0.mono fun q hq => convexOn_rescaled
      (convexOn_integral_isingPatternFreeEnergy_add_mul (ν := ν) (N := q.2) hq (hfε q.1)
        (fun θ => Submodule.smul_mem _ (s θ) (hu' θ)) (M q.2 + 1)) (inv_nonneg.2 q.2.cast_nonneg)
          q.1 _ _ _ (convex_Ioo 0 2))
    (hN0.mono fun q hq => hasDerivAt_rescaled (hD q hq) _ _ _ _ _)
    (fun y hy => tendsto_rescaled_isingPatternFreeEnergy hf hu' hα hM'
      (tendsto_randomPerceptronParisiValue_rescaled hf hfu hu hB hs hKc hK hα hp₀ hmin hy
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
  rw [integral_sub .of_finite .of_finite, sub_sub_cancel]

/-- **The largest mean of the overlap function among the minimizers.** Among the minimizers of the
variational problem for `f` there is a minimizer `p₀` with the largest value of
`∑ θ, ν θ ∫ K θ (p(r)) dr`. The mean of `∑ θ, ν θ K θ (R₁₂)` for two replicas of the model with the
activation functions `f + ε u` converges to this value, first for `N → ∞` and then for `ε → 0`. -/
theorem exists_isMinimizer_tendsto_integral_overlap_weak_patterns
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hKc : ∀ θ, Continuous (K θ))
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
    (ν := ν) hf hfu hu hB hKc hK hα
  refine ⟨p₀, hp₀, hmin, hmax, ?_⟩
  simpa only [one_mul] using tendsto_integral_overlap_weak_patterns (ν := ν) (s := fun _ => 1) hf
    hfu hu hB (by simp) hKc hK hα hM hp₀ hmin fun y _ p hp hpP => by
      simp only [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hmax p hp hpP) (sq_nonneg _)

/-- **The overlap function of one weak type.** Let `i` be a type of positive probability, and assume
that all minimizers `p` of the variational problem for `f` have the same value `k` of
`∫ K i (p(r)) dr`. Then the mean of `K i (R₁₂)` for two replicas of the model with the activation
functions `f + ε u` converges to `k`, first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_overlap_weak_patterns_of_forall_eq
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hKc : ∀ θ, Continuous (K θ))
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
  obtain ⟨p₀, hp₀, hmin, hmax, -⟩ := exists_isMinimizer_tendsto_randomPerceptronParisiValue_sub_div
    (ν := ν) hf hfu hu hB hKc hK hα
  -- the mean of a function of the type over the type `i`
  let s : Θ → ℝ := indicator {i} fun _ => 1
  have hs (g : Θ → ℝ) : ∫ θ, s θ * g θ ∂ν = ν.real {i} * g i := by
    have h1 : (fun θ => s θ * g θ) = indicator {i} g := by
      funext θ
      by_cases hθ : θ ∈ ({i} : Set Θ) <;> simp [s, hθ]
    rw [h1, integral_indicator (measurableSet_singleton i), integral_singleton, smul_eq_mul]
  have hs1 (θ : Θ) : s θ = 0 ∨ s θ = 1 := by
    by_cases hθ : θ ∈ ({i} : Set Θ) <;> simp [s, hθ]
  have hsq (y : ℝ) (g : Θ → ℝ) : ∫ θ, (1 + (y - 1) * s θ) ^ 2 * g θ ∂ν =
      ∫ θ, g θ ∂ν + (y ^ 2 - 1) * (ν.real {i} * g i) := by
    rw [← hs g, ← integral_const_mul, ← integral_add .of_finite .of_finite]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    rcases hs1 θ with h | h <;> simp only [h] <;> ring
  have h1 := tendsto_integral_overlap_weak_patterns (ν := ν) (s := s) hf hfu hu hB
    (fun θ => by rcases hs1 θ with h | h <;> simp [h]) hKc hK hα hM hp₀ hmin fun y _ p hp hpP => by
      rw [hsq y fun θ => ∫ r in (0 : ℝ)..1, K θ (p r),
        hsq y fun θ => ∫ r in (0 : ℝ)..1, K θ (p₀ r)]
      rw [h p hp hpP, h p₀ hp₀ hmin]
      exact add_le_add_left (hmax p hp hpP) _
  simp only [hs fun θ => K θ _, hs fun θ => ∫ r in (0 : ℝ)..1, K θ (p₀ r), integral_const_mul,
    h p₀ hp₀ hmin] at h1
  simpa [hi] using h1.const_mul (ν.real {i})⁻¹

/-- If the means of the overlap functions have limits `k θ` for the strengths `v θ`, then the mean
of `v θ ^ 2 k θ` is the largest value of the weighted mean among the minimizers. -/
private theorem exists_isMinimizer_integral_sq_mul_eq_of_tendsto
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hKc : ∀ θ, Continuous (K θ))
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {k : Θ → ℝ}
    {v : Θ → ℝ} (hv : ∀ θ, v θ ∈ Ioc 0 1)
    (h : ∀ θ, Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', K θ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (k θ))) :
    ∃ p₀, IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      (∀ p, IsMonotonePath 1 p →
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
          randomPerceptronParisiValue ν f α →
        ∫ θ, v θ ^ 2 * (∫ r in (0 : ℝ)..1, K θ (p r)) ∂ν ≤ ∫ θ, v θ ^ 2 * k θ ∂ν) ∧
      ∫ θ, v θ ^ 2 * (∫ r in (0 : ℝ)..1, K θ (p₀ r)) ∂ν = ∫ θ, v θ ^ 2 * k θ ∂ν := by
  have hneBot : ((𝓝[≠] (0 : ℝ)).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun hbot => ?_⟩
    have h1 : ∀ᶠ _ : ℝ × ℕ in (𝓝[≠] 0).curry atTop, False := by rw [hbot]; exact eventually_bot
    obtain ⟨_, h2⟩ := (eventually_curry_iff.1 h1).exists
    exact h2.exists.elim fun _ h => h
  obtain ⟨p₀, hp₀, hmin, hmax, hlim⟩ := exists_isMinimizer_tendsto_integral_overlap_weak_patterns
    (ν := ν) (u := fun θ x => v θ * u θ x) (K := fun θ r => v θ ^ 2 * K θ r) (B := B) hf
    (fun θ => (hfu θ).imp_right fun h => by funext x; simp [h]) (fun θ => (hu θ).const_mul _)
    (fun θ x => by
      rw [abs_mul, abs_of_pos (hv θ).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hv θ).2).trans (hB θ x))
    (fun θ => (hKc θ).const_mul _) (fun θ r hr => by
      rw [← hK θ r hr, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)) hα hM
  simp only [intervalIntegral.integral_const_mul] at hmax hlim
  have hm (ε : ℝ) : Measurable (uncurry fun θ x => f θ x + ε * (v θ * u θ x)) :=
    measurable_from_prod_countable_right fun θ =>
      (hf θ).1.add (((hu θ).const_mul (v θ)).const_mul ε)
  have hlim' : Tendsto (fun q : ℝ × ℕ => ∫ θ, v θ ^ 2 * (∫ x, ∫ σ, ∫ σ', K θ overlap[q.2, σ, σ']
      ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
      ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
      ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ∂ν) ((𝓝[≠] 0).curry atTop)
      (𝓝 (∫ θ, v θ ^ 2 * k θ ∂ν)) := by
    have := Fintype.ofFinite Θ
    simp only [integral_fintype (μ := ν) .of_finite]
    exact tendsto_finsetSum _ fun θ _ => ((h θ).const_mul _).const_smul _
  have e := tendsto_nhds_unique hlim (hlim'.congr fun q => by
    rw [integral_typedGibbs_integral_eq (hm q.1) ν
      (fun θ σ σ' => v θ ^ 2 * K θ overlap[q.2, σ, σ']) (M q.2)]
    simp only [integral_const_mul])
  exact ⟨p₀, hp₀, hmin, fun p hp hpP => (hmax p hp hpP).trans_eq e, e⟩

/-- Let the weighted mean of `w` be zero, and let it be nonpositive after the weight of every type
except one is divided by `4`. Then `w` is zero at all types of positive probability. -/
private theorem eq_zero_of_forall_integral_sq_mul_le (w : Θ → ℝ) (h0 : ∫ θ, w θ ∂ν = 0)
    (h : ∀ s : Θ → ℝ, (∀ θ, s θ = 1 ∨ s θ = 1 / 2) → ∫ θ, s θ ^ 2 * w θ ∂ν ≤ 0) {i : Θ}
    (hi : ν.real {i} ≠ 0) : w i = 0 := by
  classical
  have := Fintype.ofFinite Θ
  rw [integral_fintype .of_finite] at h0
  have hle (i : Θ) : ν.real {i} • w i ≤ 0 := by
    have h1 := h (fun θ => if θ = i then 1 else 1 / 2) fun θ => by split_ifs <;> simp
    have h2 : ∑ θ, (if θ = i then 3 / 4 * ν.real {θ} • w θ else 0) = 3 / 4 * ν.real {i} • w i := by
      simp
    have h3 : ∑ θ, ν.real {θ} • ((if θ = i then (1 : ℝ) else 1 / 2) ^ 2 * w θ) =
        1 / 4 * ∑ θ, ν.real {θ} • w θ + 3 / 4 * ν.real {i} • w i := by
      rw [← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      by_cases hθ : θ = i <;> simp only [hθ, ite_true, ite_false, smul_eq_mul] <;> ring
    rw [integral_fintype .of_finite, h3, h0] at h1
    linarith
  have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun θ _ => hle θ).1 h0 i (Finset.mem_univ i)
  exact (mul_eq_zero.1 h1).resolve_left hi

/-- **The limits of the means of the overlap functions are the values at one minimizer.** Suppose
that, for all strengths `v θ ∈ (0, 1]`, the means of `K θ (R₁₂)` for the activation functions
`f θ + ε v θ u θ` have limits `k θ` that do not depend on `v`. Then there is one minimizer `p₀` of
the variational problem for `f` with `∫ K θ (p₀(r)) dr = k θ` for all types `θ` of positive
probability. The minimizer need not be unique. -/
theorem exists_isMinimizer_forall_integral_eq_of_tendsto
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hKc : ∀ θ, Continuous (K θ))
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {k : Θ → ℝ}
    (h : ∀ v : Θ → ℝ, (∀ θ, v θ ∈ Ioc 0 1) → ∀ θ,
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', K θ overlap[q.2, σ, σ']
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 (k θ))) :
    ∃ p₀, IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      ∀ θ, ν.real {θ} ≠ 0 → ∫ r in (0 : ℝ)..1, K θ (p₀ r) = k θ := by
  have key (v : Θ → ℝ) (hv : ∀ θ, v θ ∈ Ioc 0 1) :=
    exists_isMinimizer_integral_sq_mul_eq_of_tendsto hf hfu hu hB hKc hK hα hM hv (h v hv)
  obtain ⟨p₀, hp₀, hmin, -, he⟩ := key (fun _ => 1) (by simp)
  refine ⟨p₀, hp₀, hmin, fun θ hθ => sub_eq_zero.1 (eq_zero_of_forall_integral_sq_mul_le (ν := ν)
    (fun θ => (∫ r in (0 : ℝ)..1, K θ (p₀ r)) - k θ) ?_ (fun s hs => ?_) hθ)⟩
  · rw [integral_sub .of_finite .of_finite, sub_eq_zero]
    simpa using he
  · have hs' (θ : Θ) : s θ ∈ Ioc 0 1 := by rcases hs θ with h | h <;> norm_num [h]
    obtain ⟨-, -, -, h1, -⟩ := key s hs'
    simp only [mul_sub]
    rw [integral_sub .of_finite .of_finite]
    exact sub_nonpos.2 (h1 p₀ hp₀ hmin)

end SpinGlasses
