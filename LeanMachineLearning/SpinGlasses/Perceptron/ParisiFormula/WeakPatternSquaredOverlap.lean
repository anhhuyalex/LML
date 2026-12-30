/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianTrigonometric
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.DenseSpanPow
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternOverlapArray
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The squares of the overlaps in the presence of even weak patterns

The theorems of `WeakPatternOverlapArray.lean` use weak functions such as `sin + cos`, which are not
even. If the activation functions and the weak functions are even, then the Gibbs measure does not
change under `σ ↦ -σ`, and only the squares of the overlaps carry information. This file proves that
the even weak functions `a n cos (√(n + 1) x)` determine the limit of the law of the array of all
squares `R(σˡ, σˡ')²`. The activation functions need not be even. The limit `Γ` has the
Ghirlanda–Guerra identities, so it is ultrametric (`IsGhirlandaGuerraOverlapLaw.ae_min_le`), and one
entry has the law of `p₀²` for a minimizer `p₀` of the variational problem.

The overlap function of `a cos (√(n + 1) x)` is `a² exp (-(n + 1)) cosh ((n + 1) r)`. This is the
Chebyshev polynomial `T (n + 1)` at `cosh r`, and `cosh r` is an injective function of `r²`. So the
theorem of Stone and Weierstrass gives the dense span.

## Main results

* `SpinGlasses.dense_span_overlapFunction_cos`: the dense span in the variable `r²`.
* `SpinGlasses.exists_strength_tendsto_overlapArray_sq`: every integrable activation, for strengths
  of the weak patterns that are arbitrarily close to `1`.
* `SpinGlasses.exists_tendsto_overlapArray_sq_of_convexOn`: convex Lipschitz activation functions.
* `SpinGlasses.exists_strength_tendsto_overlapArray_abs`,
  `SpinGlasses.exists_tendsto_overlapArray_abs_of_convexOn`: the same for the absolute values
  `|R(σˡ, σˡ')|`. The limit is ultrametric, and one entry has the law of `p₀`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7, has the
  corresponding results for mixed `p`-spin models. The book does not treat the perceptron.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f u : Θ → ℝ → ℝ} {B α : ℝ} {M : ℕ → ℕ}
  {i : ℕ → Θ} {a : ℕ → ℝ}

/-- **Even weak functions with a dense span of the overlap functions.** Let the types `i n` have
positive probability and the functions `a n cos (√(n + 1) x)` with `a n ≠ 0`. Their overlap
functions are continuous functions `ψ` of `r²`. With the constant `1`, these functions `ψ` have a
dense span in `C([-1, 1], ℝ)`. -/
theorem dense_span_overlapFunction_cos (hi : ∀ n, u (i n) = fun x => a n * Real.cos (√(n + 1) * x))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) :
    Dense (Submodule.span ℝ (insert 1 {ψ : C(Icc (-1 : ℝ) 1, ℝ) | ∃ θ, ν.real {θ} ≠ 0 ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, entry[ψ, r ^ 2] =
        ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))}) : Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  -- an injective continuous function with the value `cosh r` at `r ^ 2`
  let E : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun t => Real.cosh √t + min (t : ℝ) 0, by fun_prop⟩
  have hE : Injective E := StrictMono.injective fun s t (hst : (s : ℝ) < t) => by
    simp only [E, ContinuousMap.coe_mk]
    rcases le_or_gt (t : ℝ) 0 with ht | ht
    · rw [Real.sqrt_eq_zero_of_nonpos ht, Real.sqrt_eq_zero_of_nonpos (hst.le.trans ht),
        min_eq_left ht, min_eq_left (hst.le.trans ht)]
      linarith
    · have h : Real.cosh √(s : ℝ) < Real.cosh √(t : ℝ) := Real.cosh_lt_cosh.2 (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_lt_sqrt_iff_of_pos ht).2 hst)
      rw [min_eq_right ht.le]
      linarith [min_le_right (s : ℝ) 0]
  have hEr (r : ℝ) (hr : r ^ 2 ∈ Icc (-1 : ℝ) 1) : E ⟨r ^ 2, hr⟩ = Real.cosh r := by
    simp [E, Real.sqrt_sq_eq_abs, sq_nonneg]
  refine (ContinuousMap.dense_span_range_aeval_of_injective hE
    (Polynomial.Chebyshev.chebyshevTSequence ℝ)).mono (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  rcases n with _ | n
  · simpa [Polynomial.Chebyshev.chebyshevTSequence] using Submodule.subset_span (mem_insert _ _)
  -- the overlap function of the type `i n` is a multiple of `T (n + 1)` at `cosh r`
  have hc : a n ^ 2 * Real.exp (-(n + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ha n)) (Real.exp_ne_zero _)
  refine (Submodule.smul_mem_iff _ hc).1
    (Submodule.subset_span (.inr ⟨i n, hν n, fun r hr => ?_⟩))
  have hr2 : r ^ 2 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [sq_nonneg r], (sq_le_one_iff_abs_le_one r).2 (abs_le.2 hr)⟩
  simp only [hi, mul_mul_mul_comm (a n), integral_const_mul]
  rw [(integral_cos_mul_cos_and_sin_mul_sin_gaussianReal_correlated _ _ hr).1,
    projIcc_of_mem _ hr2, smul_apply, smul_eq_mul]
  have hn : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  rw [← sq, ← sq, hn, mul_assoc]
  rw [show -((n : ℝ) + 1 + (n + 1)) / 2 = -(n + 1) by ring]
  have h := Polynomial.Chebyshev.T_real_cosh r (n + 1)
  push_cast at h
  rw [← h, ← hEr r hr2, Polynomial.aeval_continuousMap_apply]
  simp [Polynomial.Chebyshev.chebyshevTSequence]

/-- **From the squares of the overlaps to their absolute values.** Let `Γ` be a law with the
Ghirlanda–Guerra identities and the quantile path `p₀²`. Then there is an ultrametric law `Γ'` with
the quantile path `p₀` and this property: if arrays with nonnegative entries have the laws `Λ q`,
and the laws of the arrays of the squares converge to `Γ`, then `Λ q` converges to `Γ'`. -/
theorem exists_tendsto_of_tendsto_map_sq {p₀ : ℝ → ℝ} (hp₀ : IsMonotonePath 1 p₀)
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure)
    (hq : IsQuantilePath Γ.toMeasure fun s => p₀ s ^ 2) :
    ∃ Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ), IsQuantilePath Γ'.toMeasure p₀ ∧
      (∀ᵐ R ∂Γ'.toMeasure, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
        min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂) ∧
      ∀ {ι : Type*} {l : Filter ι} {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)},
        (∀ q, ∀ᵐ R ∂(Λ q).toMeasure, ∀ k k', 0 ≤ R k k') →
        Tendsto (fun q => (Λ q).map fun R k k' => R k k' ^ 2) l (𝓝 Γ) → Tendsto Λ l (𝓝 Γ') := by
  let g : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun R k k' => √(R k k')
  have hg : Continuous g := by fun_prop
  refine ⟨Γ.map g, ⟨hp₀, ?_⟩, ?_, fun {ι l Λ} hΛ h => ?_⟩
  · -- the square root of an entry has the law of `√(p₀ ²) = p₀`
    have h := congrArg (Measure.map Real.sqrt) hq.map_eq
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hq.isMonotonePath.aemeasurable,
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) hg.measurable]
    refine Eq.trans (Measure.map_congr ?_) h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (Real.sqrt_sq (hp₀.mem_Icc s hs).1).symm
  · rw [ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff hg.measurable.aemeasurable ?_).2 ?_
    · simp only [ofPred_forall]
      exact .iInter fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
        .iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)
    filter_upwards [hΓ.ae_min_le] with R hR l₁ l₂ l₃ h1 h2 h3
    exact (Real.sqrt_monotone.map_min).symm.trans_le (Real.sqrt_le_sqrt (hR l₁ l₂ l₃ h1 h2 h3))
  · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Γ h hg).congr fun q =>
      ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hg.measurable (by fun_prop)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hΛ q] with R hR
    exact funext₂ fun k k' => Real.sqrt_sq (hR k k')

/-- The law of the squares of the entries for the array of the absolute values of the overlaps, and
the sign of the entries. -/
private theorem map_sq_overlapArray_abs (F : Θ → ℝ → ℝ) (N m : ℕ)
    {Λ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : Λ.toMeasure = ((Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]).bind fun x =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[N, F, x]).map
        fun σ l l' => |overlap[N, σ l, σ l']|) :
    (Λ.map fun R k k' => R k k' ^ 2).toMeasure =
        ((Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]).bind fun x =>
          Measure.infinitePi fun _ : ℕ => typedGibbs[N, F, x]).map
            (fun σ l l' => overlap[N, σ l, σ l'] ^ 2) ∧
      ∀ᵐ R ∂Λ.toMeasure, ∀ k k', 0 ≤ R k k' := by
  have hm : Measurable fun (σ : ℕ → Fin N → ℤˣ) (l l' : ℕ) => |overlap[N, σ l, σ l']| := by
    fun_prop
  constructor
  · rw [ProbabilityMeasure.toMeasure_map, hΛ, Measure.map_map (by fun_prop) hm]
    simp only [comp_def, sq_abs]
  · rw [hΛ]
    refine (ae_map_iff hm.aemeasurable ?_).2 (ae_of_all _ fun σ k k' => abs_nonneg _)
    simp only [ofPred_forall]
    exact .iInter fun _ => .iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)

variable [IsProbabilityMeasure ν] [MeasurableSingletonClass Θ]

/-- **The law of the squares of all overlaps, without a hypothesis on the minimizers.** Let `f` be
an integrable activation. Let `u` be bounded with `f θ = 0` or `u θ = 0` for every type. Let the
types `i n` have positive probability and the even weak functions `a n cos (√(n + 1) x)` with
`a n ≠ 0`. Then for each `δ > 0` there are strengths `v > 0` with `|v - 1| ≤ δ` and a minimizer `p₀`
of the variational problem for `f`, such that the law of the squares `R(σˡ, σˡ')²` of the overlaps
for the activation functions `f θ + ε v θ u θ` converges to the law `Γ` with the Ghirlanda–Guerra
identities and the quantile path `p₀²`. -/
theorem exists_strength_tendsto_overlapArray_sq
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * Real.cos (√(n + 1) * x))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hα : 0 < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Θ → ℝ, Measurable v ∧ (∀ θ, 0 < v θ) ∧ (∀ θ, |v θ - 1| ≤ δ) ∧
      ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)), IsMonotonePath 1 p₀ ∧
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
          randomPerceptronParisiValue ν f α ∧
        IsQuantilePath Γ.toMeasure (fun s => p₀ s ^ 2) ∧
        IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
        ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
          ∀ Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ),
            (∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) =>
              typedPatternLaw[ν, q.2]).bind fun x => Measure.infinitePi fun _ : ℕ =>
                typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]).map
                  fun σ l l' => overlap[q.2, σ l, σ l'] ^ 2) →
            Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) :=
  exists_strength_tendsto_overlapArray_pow_of_dense_span hf hfu hu hB (fun _ _ _ => rfl)
    (dense_span_overlapFunction_cos hi ha hν) hα hδ

/-- **The law of the squares of all overlaps for random convex activation functions.** Let almost
every `f θ` be convex and Lipschitz with a square integrable Lipschitz constant, and let the weak
functions be the even functions of `dense_span_overlapFunction_cos`. Then, for every density
`α > 0`, the law of the array of the squares `R(σˡ, σˡ')²` converges to the law `Γ` with the
Ghirlanda–Guerra identities and the quantile path `p₀²`, where `p₀` is the minimizer of the
variational problem for `f`. There is no hypothesis on the minimizer. -/
theorem exists_tendsto_overlapArray_sq_of_convexOn {L : Θ → ℝ≥0}
    (hf : IsIntegrableActivation ν f) (hL2 : Integrable (fun θ => (L θ : ℝ) ^ 2) ν)
    (hL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hfu : ∀ θ, f θ = 0 ∨ u θ = 0) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * Real.cos (√(n + 1) * x))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => overlap[q.2, σ l, σ l'] ^ 2) :
    ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)), IsMonotonePath 1 p₀ ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      IsQuantilePath Γ.toMeasure (fun s => p₀ s ^ 2) ∧ IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) :=
  exists_tendsto_overlapArray_pow_of_convexOn_of_dense_span hf hL2 hL hconv hfu hu hB
    (fun _ _ _ => rfl) (dense_span_overlapFunction_cos hi ha hν) hα hM hΛ

/-- **The law of the absolute values of all overlaps, without a hypothesis on the minimizers.** In
the setting of `exists_strength_tendsto_overlapArray_sq`, the law of the array of the absolute
values `|R(σˡ, σˡ')|` converges to an ultrametric law whose quantile path is a minimizer `p₀` of the
variational problem for `f`. -/
theorem exists_strength_tendsto_overlapArray_abs
    (hf : IsIntegrableActivation ν f) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * Real.cos (√(n + 1) * x))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hα : 0 < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Θ → ℝ, Measurable v ∧ (∀ θ, 0 < v θ) ∧ (∀ θ, |v θ - 1| ≤ δ) ∧
      ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
          randomPerceptronParisiValue ν f α ∧
        IsQuantilePath Γ.toMeasure p₀ ∧
        (∀ᵐ R ∂Γ.toMeasure, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
          min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂) ∧
        ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
          ∀ Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ),
            (∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) =>
              typedPatternLaw[ν, q.2]).bind fun x => Measure.infinitePi fun _ : ℕ =>
                typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]).map
                  fun σ l l' => |overlap[q.2, σ l, σ l']|) →
            Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  obtain ⟨v, hvm, hv0, hv1, p₀, Γ, hp₀, h, hq, hΓ, hlim⟩ :=
    exists_strength_tendsto_overlapArray_sq hf hfu hu hB hi ha hν hα hδ
  obtain ⟨Γ', hq', hΓ', hlim'⟩ := exists_tendsto_of_tendsto_map_sq hp₀ hΓ hq
  refine ⟨v, hvm, hv0, hv1, p₀, Γ', h, hq', hΓ', fun M hM Λ hΛ => ?_⟩
  have hs (q : ℝ × ℕ) :=
    map_sq_overlapArray_abs (fun θ x => f θ x + q.1 * (v θ * u θ x)) q.2 (M q.2) (hΛ q)
  exact hlim' (fun q => (hs q).2) (hlim M hM _ fun q => (hs q).1)

/-- **The law of the absolute values of all overlaps for random convex activation functions.** In
the setting of `exists_tendsto_overlapArray_sq_of_convexOn`, the law of the array of the absolute
values `|R(σˡ, σˡ')|` converges to an ultrametric law whose quantile path is the minimizer `p₀` of
the variational problem for `f`. -/
theorem exists_tendsto_overlapArray_abs_of_convexOn {L : Θ → ℝ≥0}
    (hf : IsIntegrableActivation ν f) (hL2 : Integrable (fun θ => (L θ : ℝ) ^ 2) ν)
    (hL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ)) (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ))
    (hfu : ∀ θ, f θ = 0 ∨ u θ = 0) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hi : ∀ n, u (i n) = fun x => a n * Real.cos (√(n + 1) * x))
    (ha : ∀ n, a n ≠ 0) (hν : ∀ n, ν.real {i n} ≠ 0) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {Λ : ℝ × ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ q, (Λ q).toMeasure = ((Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2]).bind
      fun x => Measure.infinitePi fun _ : ℕ =>
        typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]).map
          fun σ l l' => |overlap[q.2, σ l, σ l']|) :
    ∃ (p₀ : ℝ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p₀ ∂ν : ℝ) : EReal) + isingEntropy p₀ =
        randomPerceptronParisiValue ν f α ∧
      IsQuantilePath Γ.toMeasure p₀ ∧
      (∀ᵐ R ∂Γ.toMeasure, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
        min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂) ∧
      Tendsto Λ ((𝓝[≠] 0).curry atTop) (𝓝 Γ) := by
  have hs (q : ℝ × ℕ) :=
    map_sq_overlapArray_abs (fun θ x => f θ x + q.1 * u θ x) q.2 (M q.2) (hΛ q)
  obtain ⟨p₀, Γ, hp₀, h, hq, hΓ, hlim⟩ := exists_tendsto_overlapArray_sq_of_convexOn hf hL2 hL hconv
    hfu hu hB hi ha hν hα hM fun q => (hs q).1
  obtain ⟨Γ', hq', hΓ', hlim'⟩ := exists_tendsto_of_tendsto_map_sq hp₀ hΓ hq
  exact ⟨p₀, Γ', h, hq', hΓ', hlim' (fun q => (hs q).2) hlim⟩

end SpinGlasses
