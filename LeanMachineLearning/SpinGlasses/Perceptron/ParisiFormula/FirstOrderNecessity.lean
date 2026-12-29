/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightFunctionTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyFirstVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldStrongConcavity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FirstOrderCondition
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OptimalFieldPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw

/-!
# The first-order condition of the Ising perceptron is necessary

The file `FirstOrderCondition.lean` gives a condition at a path `p` and an optimal field path `h` of
`p` that implies that `p` minimizes `α V + S`. This file proves the converse. Let `p` be a minimizer
with values in `[0, c]`, `c < 1`. For every `v ∈ [0, c]` there are an optimal field path `h` of `p`
and a number `t ≥ 0` with `α (J v - ∫ J (p u) du) + (Γ t - ∫ Γ (h u) du) + ∫ h p ≤ t v`, where `J`
and `Γ` are the integrals of the second moments for `V` at `p` and for `ℓ` at `h`. The field path
`h` may depend on `v`. But the optimal field path of `p` is unique up to a set of measure zero
(`FieldStrongConcavity.lean`), so one `h` serves for all `v`, and the condition characterizes the
minimizers.

The proof moves a small part of the mass of the law of `p` to `v`, or more generally in the
direction of the law of any path `p'`. It compares the first variation of `V` with the one of the
entropy in `EntropyFirstVariation.lean`. The bound `c < 1` is no restriction for minimizers over all
paths (`MinimizerBelowOne.lean`). The sign of `α` has no effect.

## Main results

* `SpinGlasses.IsMonotonePath.tendsto_integral_monotonePathRecursion_sub_div`: the first variation
  of the mean value for a random activation.
* `SpinGlasses.IsMonotonePath.exists_fields_of_forall_le`: the necessary condition in the direction
  of any path.
* `SpinGlasses.IsMonotonePath.exists_field_of_forall_le`: the condition at a number `v`.
* `SpinGlasses.IsMonotonePath.exists_field_of_forall_le_of_lipschitzWith`: the same for convex
  Lipschitz activations, which need not be differentiable.
* `SpinGlasses.randomPerceptronParisiValue_eq_iff_of_lipschitzWith`: a path below `1` is a minimizer
  if and only if the condition holds with its optimal field path.

## References

* A. Jagannath and I. Tobasco, *Some properties of the phase diagram for mixed p-spin glasses*,
  arXiv:1504.02731, Corollary 3.7: the variation of the law towards a point mass, for mixed `p`-spin
  models.
* P. M. Aronow and P. Lopatto, *The negative spherical perceptron*, 2026, Part II, Proposition 2.11:
  necessary conditions for the spherical perceptron with a half-space constraint. No source was
  found for the Ising perceptron.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace SpinGlasses

open scoped PathLaw

/-- The distribution function of the law of the path `q`. -/
local notation "𝔽[" q "]" => fun s =>
  Measure.real (Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))) (Iic s)

/-- The second moments of the derivative for the field functional at the path `h`. -/
local notation "𝔤[" T ", " h "]" =>
  parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T 𝔽[h]

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ} {D D₂ T c v α : ℝ} {p p' : ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

/-- **The first variation of the mean value for a random activation.** The law of the path moves
from the law of `p` in the direction of the law of `p'`. The second moments are the ones at `p`. -/
theorem IsMonotonePath.tendsto_integral_monotonePathRecursion_sub_div
    (hm : Measurable (Function.uncurry f)) (hf : ∀ θ, Differentiable ℝ (f θ))
    (hD : ∀ θ x, |deriv (f θ) x| ≤ D) (hf' : ∀ θ, Differentiable ℝ (deriv (f θ)))
    (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂) (h0 : Integrable (fun θ => f θ 0) ν)
    (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hQ : ∀ e ∈ Ioo (0 : ℝ) 1, IsMonotonePath T (Q e))
    (hlaw : ∀ e ∈ Ioo (0 : ℝ) 1,
      𝓛[Q e] = ENNReal.ofReal (1 - e) • 𝓛[p] + ENNReal.ofReal e • 𝓛[p']) :
    Tendsto (fun e => ((∫ θ, monotonePathRecursion (f θ) T (Q e) ∂ν) -
      ∫ θ, monotonePathRecursion (f θ) T p ∂ν) / e) (𝓝[>] 0)
      (𝓝 (((∫ θ, (∫ u in (0 : ℝ)..1, ∫ t in 0..p u,
          parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) ∂ν) -
        ∫ θ, (∫ u in (0 : ℝ)..1, ∫ t in 0..p' u,
          parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) ∂ν) / 2)) := by
  have hL (θ : Θ) := (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)
  have hw := hp.weight_measureReal_Iic T
  have hmem : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hi {q : ℝ → ℝ} (hq : IsMonotonePath T q) :=
    hq.integrable_monotonePathRecursion (ν := ν) hm hf hD h0
  have key := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
    (F := fun e θ => (monotonePathRecursion (f θ) T (Q e) - monotonePathRecursion (f θ) T p) / e)
    (f := fun θ => ((∫ u in (0 : ℝ)..1, ∫ t in 0..p u,
        parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) -
      ∫ u in (0 : ℝ)..1, ∫ t in 0..p' u, parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] t) / 2)
    (fun _ => (D.toNNReal : ℝ) ^ 2 / 2 * ∫ u in (0 : ℝ)..1, |p' u - p u|)
    (hmem.mono fun e he => (((hi (hQ e he)).sub (hi hp)).div_const e).aestronglyMeasurable)
    (hmem.mono fun e he => ae_of_all _ fun θ => ?_) (integrable_const _) (ae_of_all _ fun θ => ?_)
  · have hJ {q : ℝ → ℝ} (hq : IsMonotonePath T q) :=
      hp.integrable_integral_integral_secondMoment (ν := ν) hm hf hD hf' hD₂ hq
    rw [integral_div, integral_sub (hJ hp) (hJ hp')] at key
    refine key.congr' (hmem.mono fun e he => ?_)
    rw [integral_div, integral_sub (hi (hQ e he)) (hi hp)]
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos he.1, div_le_iff₀ he.1]
    refine ((abs_monotonePathRecursion_sub_le (hL θ) hp (hQ e he)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq (mul_assoc _ _ _).symm
    have h1 := (hQ e he).integral_abs_sub_le_of_map_eq_add hp hp hp' hp hp (sub_nonneg.2 he.2.le)
      he.1.le (hlaw e he) (by
        rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 he.2.le) he.1.le]
        simp)
    simpa [mul_comm] using h1
  · have := hp.isProbabilityMeasure_map
    have := hp'.isProbabilityMeasure_map
    rw [← hp.integral_measureReal_Iic_sub_mul hp'
      (continuousOn_parisiDerivSecondMomentOfWeight (hf θ) (hD θ) (hf' θ) (hD₂ θ) hw.1 hw.2)]
    exact hp.tendsto_monotonePathRecursion_sub_div hp' (hf θ) (hD θ) (hf' θ) (hD₂ θ) (hconv θ) hQ
      fun e he t => by
        rw [hlaw e he, measureReal_smul_add_smul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (sub_nonneg.2 he.2.le), ENNReal.toReal_ofReal he.1.le]

/-- **The first-order condition is necessary, in the direction of a path** `p'`. Let `p` minimize
`α V + S` over the paths with values in `[0, c]`, where `c ≤ 𝔼 tanh² (z √R)`. Then there are an
optimal field path `h` of `p` and a field path `h'`, both with values in `[0, R]`, with
`α (∫ J (p' u) du - ∫ J (p u) du) + (∫ Γ (h' u) du - ∫ Γ (h u) du) + ∫ h p ≤ ∫ h' p'`. The path `h'`
is constant where `p'` is constant. -/
theorem IsMonotonePath.exists_fields_of_forall_le {R : ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ θ, Differentiable ℝ (f θ))
    (hD : ∀ θ x, |deriv (f θ) x| ≤ D) (hf' : ∀ θ, Differentiable ℝ (deriv (f θ)))
    (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂) (h0 : Integrable (fun θ => f θ 0) ν)
    (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) (hR : 0 ≤ R)
    (hc : c ≤ ∫ z, Real.tanh (z * √R) ^ 2 ∂gaussianReal 0 1) (hcT : c ≤ T)
    (hp : IsMonotonePath c p) (hp' : IsMonotonePath c p')
    (hmin : ∀ q, IsMonotonePath c q →
      ((α * ∫ θ, monotonePathRecursion (f θ) T p ∂ν : ℝ) : EReal) + isingEntropy p ≤
        ((α * ∫ θ, monotonePathRecursion (f θ) T q ∂ν : ℝ) : EReal) + isingEntropy q) :
    ∃ h h', IsMonotonePath R h ∧ IsMonotonePath R h' ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, p' u = p' w → h' u = h' w) ∧ isingEntropy p =
        ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal) ∧
      α * ((∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p' u,
          parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] s) ∂ν) -
        ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u,
          parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] s) ∂ν) +
      ((∫ u in (0 : ℝ)..1, ∫ s in 0..h' u,
          𝔤[R, h] s) -
        ∫ u in (0 : ℝ)..1, ∫ s in 0..h u,
          𝔤[R, h] s) +
      (∫ u in (0 : ℝ)..1, h u * p u) ≤ ∫ u in (0 : ℝ)..1, h' u * p' u := by
  choose! Q hQ hlaw using fun e (he : e ∈ Ioo (0 : ℝ) 1) => hp.exists_map_eq_add hp'
    (sub_nonneg.2 he.2.le) he.1.le (sub_add_cancel 1 e)
  have hV := ((hp.mono hcT).tendsto_integral_monotonePathRecursion_sub_div hm hf hD hf' hD₂ h0
    hconv (hp'.mono hcT) (fun e he => (hQ e he).mono hcT) hlaw).const_mul (-α)
  obtain ⟨h, h', hh, hh', heq, hS, hle⟩ := hp.exists_fields_of_add_le_isingEntropy hR hc hp' hQ hlaw
    hV (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
      obtain ⟨g, hg, hgs⟩ := hp.exists_field_eq_isingEntropy hR hc
      obtain ⟨g', hg', hgs'⟩ := (hQ e he).exists_field_eq_isingEntropy hR hc
      have h1 := hmin _ (hQ e he)
      simp only [hgs, hgs', ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 ⊢
      rw [mul_left_comm, mul_div_cancel₀ _ he.1.ne']
      linarith)
  refine ⟨h, h', hh, hh', heq, hS, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have hw := hh.weight_measureReal_Iic R
  rw [hh.integral_measureReal_Iic_sub_mul hh'
    (continuousOn_parisiDerivSecondMomentOfWeight h1 h2 h3 h4 hw.1 hw.2)] at hle
  linarith

/-- **The first-order condition is necessary.** Let `p` minimize `α V + S` over the paths with
values in `[0, c]`, where `c < 1`. For every `v ∈ [0, c]` there are an optimal field path `h` of
`p`, with values in some `[0, R]`, and a number `t ∈ [0, R]` with
`α (J v - ∫ J (p u) du) + (Γ t - ∫ Γ (h u) du) + ∫ h p ≤ t v`. This is the condition of
`SpinGlasses.randomPerceptronParisiValue_eq_of_forall_exists_le`, with an `h` that may depend on
`v`. -/
theorem IsMonotonePath.exists_field_of_forall_le
    (hm : Measurable (Function.uncurry f)) (hf : ∀ θ, Differentiable ℝ (f θ))
    (hD : ∀ θ x, |deriv (f θ) x| ≤ D) (hf' : ∀ θ, Differentiable ℝ (deriv (f θ)))
    (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂) (h0 : Integrable (fun θ => f θ 0) ν)
    (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) (hc : c < 1) (hcT : c ≤ T) (hp : IsMonotonePath c p)
    (hmin : ∀ q, IsMonotonePath c q →
      ((α * ∫ θ, monotonePathRecursion (f θ) T p ∂ν : ℝ) : EReal) + isingEntropy p ≤
        ((α * ∫ θ, monotonePathRecursion (f θ) T q ∂ν : ℝ) : EReal) + isingEntropy q)
    (hv : v ∈ Icc 0 c) :
    ∃ R > 0, ∃ h, IsMonotonePath R h ∧ isingEntropy p =
        ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal) ∧
      ∃ t ∈ Icc 0 R,
        α * ((∫ θ, (∫ s in 0..v, parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] s) ∂ν) -
          ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u,
            parisiDerivSecondMomentOfWeight (f θ) T 𝔽[p] s) ∂ν) +
        ((∫ s in 0..t, 𝔤[R, h] s) - ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[R, h] s) +
        (∫ u in (0 : ℝ)..1, h u * p u) ≤ t * v := by
  -- a number above `c`, so that the bound of the fields is positive
  obtain ⟨R, hcR, hR⟩ := exists_integral_tanh_sq_sqrt_eq (c := (c + 1) / 2)
    ⟨by linarith [hp.nonneg_total], by linarith⟩
  have hR0 : 0 < R := by linarith [hp.nonneg_total]
  obtain ⟨h, h', hh, hh', heq, hS, hle⟩ := hp.exists_fields_of_forall_le (p' := fun _ => v) hm hf hD
    hf' hD₂ h0 hconv hR0.le (by rw [hR]; linarith) hcT ⟨monotoneOn_const, fun _ _ => hv⟩ hmin
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨R, hR0, h, hh, hS, h' (1 / 2), hh'.mem_Icc _ h2, ?_⟩
  have e (g : ℝ → ℝ) : ∫ u in (0 : ℝ)..1, g (h' u) = g (h' (1 / 2)) := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => g (h' (1 / 2)))]
    · simp
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu1 hu
    rw [uIoc_of_le zero_le_one] at hu
    rw [heq u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩ _ h2 rfl]
  rw [e fun x => ∫ s in 0..x, 𝔤[R, h] s, e fun x => x * v] at hle
  simpa using hle

/-- **The first-order condition is necessary for convex Lipschitz activations,** which need not be
differentiable. Let `p` minimize `α V + S` over the paths with values in `[0, S]`, where `S < 1`.
The second moments for `V` are those of the smoothings of the activations with the variance `1 - S`.
The condition is the one of `SpinGlasses.randomPerceptronParisiValue_eq_of_lipschitzWith`, with a
field path `h` that may depend on `v`. -/
theorem IsMonotonePath.exists_field_of_forall_le_of_lipschitzWith {K : ℝ≥0} {S : ℝ}
    (hm : Measurable (Function.uncurry f)) (hL : ∀ θ, LipschitzWith K (f θ))
    (h0 : Integrable (fun θ => f θ 0) ν) (hconv : ∀ θ, ConvexOn ℝ univ (f θ))
    (hS : S < 1) (hp : IsMonotonePath S p)
    (hmin : ∀ q, IsMonotonePath S q →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ≤
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν : ℝ) : EReal) + isingEntropy q)
    (hv : v ∈ Icc 0 S) :
    ∃ R > 0, ∃ h, IsMonotonePath R h ∧ isingEntropy p =
        ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal) ∧
      ∃ t ∈ Icc 0 R,
        α * ((∫ θ, (∫ s in 0..v, parisiDerivSecondMomentOfWeight (fun x =>
            Real.log (∫ y, Real.exp (f θ (x + √(1 - S) * y)) ∂gaussianReal 0 1)) S 𝔽[p] s) ∂ν) -
          ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u, parisiDerivSecondMomentOfWeight (fun x =>
            Real.log (∫ y, Real.exp (f θ (x + √(1 - S) * y)) ∂gaussianReal 0 1)) S 𝔽[p] s) ∂ν) +
        ((∫ s in 0..t, 𝔤[R, h] s) - ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[R, h] s) +
        (∫ u in (0 : ℝ)..1, h u * p u) ≤ t * v := by
  obtain ⟨D₂, hm1, hi1, h⟩ := exists_bounds_smoothing_of_lipschitzWith hm hL h0 hconv hS
  refine hp.exists_field_of_forall_le hm1 (fun θ => (h θ).1) (fun θ => (h θ).2.1)
    (fun θ => (h θ).2.2.1) (fun θ => (h θ).2.2.2.1) hi1 (fun θ => (h θ).2.2.2.2) hS le_rfl
    (fun q hq => ?_) hv
  have e {q : ℝ → ℝ} (hq : IsMonotonePath S q) (θ : Θ) := monotonePathRecursion_eq_of_smoothing
    (hL θ).continuous.measurable (hL θ).isBigO_one_add_abs hq hS.le
  simpa only [e hp, e hq] using hmin q hq

/-- **The first-order condition characterizes the minimizers.** Let the activations be convex and
`K`-Lipschitz, let `α ≥ 0`, let `p` be a path with values in `[0, S]` for a number `S < 1`, and let
`h` be an optimal field path of `p`. Then `p` attains the infimum in the variational formula if and
only if for every `v ∈ [0, 1)` there is a number `t ≥ 0` with
`α (J v - ∫ J (p u) du) + (Γ t - ∫ Γ (h u) du) + ∫ h p ≤ t v`. The same `h` serves for all `v`,
because the optimal field path is unique up to a set of measure zero. The number `S' ≥ v` is the
total variance in `J`, and the smoothings have the variance `1 - S'`. The number `T` is the total
variance in `Γ`. -/
theorem randomPerceptronParisiValue_eq_iff_of_lipschitzWith {K : ℝ≥0} {S R : ℝ} {h : ℝ → ℝ}
    (hm : Measurable (Function.uncurry f)) (hL : ∀ θ, LipschitzWith K (f θ))
    (h0 : Integrable (fun θ => f θ 0) ν) (hconv : ∀ θ, ConvexOn ℝ univ (f θ)) (hα : 0 ≤ α)
    (hS : S < 1) (hp : IsMonotonePath S p) (hh : IsMonotonePath R h) (hopt : isingEntropy p =
      ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal)) :
    (randomPerceptronParisiValue ν f α : EReal) =
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ↔
      ∀ v ∈ Ico (0 : ℝ) 1, ∃ S' ∈ Ioo (0 : ℝ) 1, v ≤ S' ∧ IsMonotonePath S' p ∧
        ∃ T, 0 < T ∧ R ≤ T ∧ ∃ t ∈ Icc 0 T,
        α * ((∫ θ, (∫ s in 0..v, parisiDerivSecondMomentOfWeight (fun x =>
            Real.log (∫ y, Real.exp (f θ (x + √(1 - S') * y)) ∂gaussianReal 0 1)) S' 𝔽[p] s) ∂ν) -
          ∫ θ, (∫ u in (0 : ℝ)..1, ∫ s in 0..p u, parisiDerivSecondMomentOfWeight (fun x =>
            Real.log (∫ y, Real.exp (f θ (x + √(1 - S') * y)) ∂gaussianReal 0 1)) S' 𝔽[p] s) ∂ν) +
        ((∫ s in 0..t, 𝔤[T, h] s) - ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[T, h] s) +
        (∫ u in (0 : ℝ)..1, h u * p u) ≤ t * v := by
  refine ⟨fun hval v hv => ?_, fun hcond =>
    randomPerceptronParisiValue_eq_of_lipschitzWith hm hL h0 hconv hα hh hcond hopt.le⟩
  have hS' : max (max v S) (1 / 2) < 1 := max_lt (max_lt hv.2 hS) (by norm_num)
  have hvS : v ≤ max (max v S) (1 / 2) := (le_max_left _ _).trans (le_max_left _ _)
  have hpS := hp.mono ((le_max_right v S).trans (le_max_left _ (1 / 2)))
  obtain ⟨R', hR', h', hh', hopt', t, ht, hle⟩ :=
    hpS.exists_field_of_forall_le_of_lipschitzWith (v := v) (α := α) hm hL h0 hconv hS'
      (fun q hq => hval.symm.trans_le ((IsIntegrableActivation.of_lipschitzWith hm hL
        h0).randomPerceptronParisiValue_le_add_isingEntropy hα (hq.mono hS'.le))) ⟨hv.1, hvS⟩
  refine ⟨_, ⟨by positivity, hS'⟩, hvS, hpS, max R R', by positivity, le_max_left _ _, t,
    ⟨ht.1, ht.2.trans (le_max_right _ _)⟩, ?_⟩
  -- the optimal field path for `v` is equal to `h` almost everywhere
  have hae := hp.field_ae_eq_of_isingEntropy_eq hh hh' hopt hopt'
  have hae' : ∀ᵐ u, u ∈ uIoc (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 ∧ h u = h' u := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae, Measure.ae_ne volume (1 : ℝ)]
      with u hu hu1 hu01
    rw [uIoc_of_le zero_le_one] at hu01
    exact ⟨⟨hu01.1, lt_of_le_of_ne hu01.2 hu1⟩, hu ⟨hu01.1, lt_of_le_of_ne hu01.2 hu1⟩⟩
  have e {t : ℝ} (ht : t ∈ Icc 0 R') :
      ∫ s in 0..t, 𝔤[max R R', h] s = ∫ s in 0..t, 𝔤[R', h'] s := by
    rw [Measure.map_congr hae]
    exact hh'.integral_fieldSecondMoment_eq hR' le_rfl (le_max_right _ _) ht
  have e1 : ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[max R R', h] s =
      ∫ u in (0 : ℝ)..1, ∫ s in 0..h' u, 𝔤[R', h'] s :=
    intervalIntegral.integral_congr_ae (hae'.mono fun u hu hu01 => by
      rw [(hu hu01).2, e (hh'.mem_Icc u (hu hu01).1)])
  have e2 : ∫ u in (0 : ℝ)..1, h u * p u = ∫ u in (0 : ℝ)..1, h' u * p u :=
    intervalIntegral.integral_congr_ae (hae'.mono fun u hu hu01 => by rw [(hu hu01).2])
  rwa [e ht, e1, e2]

end SpinGlasses
