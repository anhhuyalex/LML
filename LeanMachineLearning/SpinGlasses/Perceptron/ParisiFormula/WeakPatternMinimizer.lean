/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.KernelCorrelationLipschitz
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ActivationMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion

/-!
# The minimizer for many weak random patterns

Take patterns with the activation functions `f θ`, and `ε⁻²` times as many patterns with the weak
activation functions `ε u θ`. For `ε → 0` the variational value converges, up to a constant, to the
infimum over the monotone paths `q` of

`∫ V_{f θ}(q) dν + ½ (∫ 𝔼 u θ (G)² dν' - ∫ ∫ K θ (q(s)) ds dν') + S(q)`,

by `SpinGlasses.abs_randomPerceptronParisiValue_add_smul_measure_sub_le`. Here `K θ r` is the mean
of `u θ X u θ Y` for two standard Gaussian variables with the covariance `r`. This file proves that
this problem has exactly one minimizer, if almost every `f θ` is convex and Lipschitz and if the
function `ξ(r) = ∫ K θ r dν'` is Lipschitz on `[0, 1]`.

The function `ξ` is Lipschitz if the functions `u θ` are Lipschitz. It can fail to be Lipschitz for
a discontinuous `u`. If `u` is the sign function, then `K r = 2 / π arcsin r`, and the slope is
infinite at `r = 1`.

## Main results

* `SpinGlasses.lipschitzOnWith_overlapFunction`: the overlap function of a function with the
  Lipschitz constant `L` has the Lipschitz constant `L ^ 2` on `[-1, 1]`.
* `SpinGlasses.lipschitzOnWith_integral_overlapFunction`: the mean of overlap functions.
* `SpinGlasses.IsIntegrableActivation.exists_forall_add_overlapFunction_add_isingEntropy_eq_iff`:
  there is exactly one minimizer.

## References

* No source was found for these statements. For the uniqueness of the Parisi measure of mixed
  `p`-spin models see A. Auffinger and W.-K. Chen, *The Parisi formula has a unique minimizer*,
  arXiv:1402.5132.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν ν' : Measure Θ} {f u K : Θ → ℝ → ℝ} {B : ℝ}
  {L : Θ → ℝ≥0}

/-! ### The overlap function of a Lipschitz function -/

/-- **The overlap function of a Lipschitz function is Lipschitz** on `[-1, 1]`: if `u` has the
Lipschitz constant `L`, then `K` has the Lipschitz constant `L ^ 2`. The derivative of `K` at `r` is
the overlap function of `u'`. -/
theorem lipschitzOnWith_overlapFunction {u K : ℝ → ℝ} {L : ℝ≥0} (hu : LipschitzWith L u)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r) :
    LipschitzOnWith (L ^ 2) K (Icc (-1) 1) := by
  intro r hr r' hr'
  rw [pow_two L]
  simpa only [hK r hr, hK r' hr'] using
    lipschitzOnWith_integral_mul_gaussianReal_correlated hu hu hr hr'

/-- **The mean of the overlap functions over the types is Lipschitz** on `[-1, 1]`, if almost every
`u θ` is Lipschitz with the constant `L θ` and `L ^ 2` is integrable. The constant is the integral
of `L ^ 2`. -/
theorem lipschitzOnWith_integral_overlapFunction [IsFiniteMeasure ν'] (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hL : Integrable (fun θ => (L θ : ℝ) ^ 2) ν') (huL : ∀ᵐ θ ∂ν', LipschitzWith (L θ) (u θ)) :
    LipschitzOnWith (∫ θ, (L θ : ℝ) ^ 2 ∂ν').toNNReal (fun r => ∫ θ, K θ r ∂ν') (Icc (-1) 1) := by
  have hi {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : Integrable (fun θ => K θ r) ν' :=
    .of_bound (measurable_overlapFunction hu hK measurable_id measurable_const
      fun _ => hr).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun θ => abs_overlapFunction_le (hB θ) (hK θ) hr)
  refine .of_dist_le_mul fun r hr r' hr' => ?_
  rw [Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _), dist_eq_norm,
    ← integral_sub (hi hr) (hi hr'), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hL.mul_const _) (huL.mono fun θ hθ => ?_)
  simpa [dist_eq_norm] using (lipschitzOnWith_overlapFunction hθ (hK θ)).dist_le_mul r hr r' hr'

/-! ### Exactly one minimizer -/

/-- The weighted mean over the types and the integral along a path can be interchanged, for the
overlap functions of bounded functions. -/
theorem integral_mul_integral_overlapFunction_comm [IsFiniteMeasure ν']
    (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {w : Θ → ℝ} (hw : Integrable w ν') {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    ∫ θ, w θ * (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν' =
      ∫ s in (0 : ℝ)..1, ∫ θ, w θ * K θ (p s) ∂ν' := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by norm_num)
  obtain ⟨p', hp', hr, hae⟩ := hp.aemeasurable.exists_ae_eq_range_subset
    ((ae_restrict_mem measurableSet_Ioo).mono hp.mem_Icc) (nonempty_Icc.2 zero_le_one)
  have hI (s : ℝ) : p' s ∈ Icc (-1 : ℝ) 1 := hsub (hr (mem_range_self s))
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have e (θ : Θ) : ∫ s in Ioo (0 : ℝ) 1, K θ (p s) = ∫ s in Ioo (0 : ℝ) 1, K θ (p' s) :=
    integral_congr_ae (hae.mono fun s hs => congrArg (K θ) hs)
  have e' : ∫ s in Ioo (0 : ℝ) 1, ∫ θ, w θ * K θ (p s) ∂ν' =
      ∫ s in Ioo (0 : ℝ) 1, ∫ θ, w θ * K θ (p' s) ∂ν' :=
    integral_congr_ae (hae.mono fun s hs => congrArg (fun r => ∫ θ, w θ * K θ r ∂ν') hs)
  simp only [e, e', ← integral_const_mul]
  refine integral_integral_swap ((hw.comp_fst _).mul_bdd (c := B ^ 2) ?_ ?_)
  · exact (measurable_overlapFunction hu hK measurable_fst (hp'.comp measurable_snd)
      fun z => hI z.2).aestronglyMeasurable
  · exact ae_of_all _ fun z => abs_overlapFunction_le (hB z.1) (hK z.1) (hI z.2)

/-- **Exactly one minimizer for many weak patterns.** Let almost every activation function `f θ` be
convex and Lipschitz, with square integrable Lipschitz constants. Let `u θ` be bounded functions
with the overlap functions `K θ`, and let `r ↦ ∫ K θ r ∂ν'` be Lipschitz on `[0, 1]`. Then there is
a monotone path `p` such that a monotone path `q` attains the variational value of
`∫ V_{f θ}(q) ∂ν + ½ (c - ∫ ∫ K θ (q(s)) ds ∂ν') + S(q)` if and only if `q = p` almost everywhere.
For the weak patterns, `c = ∫ 𝔼 u θ (G)² ∂ν'`. -/
theorem IsIntegrableActivation.exists_forall_add_overlapFunction_add_isingEntropy_eq_iff
    [SFinite ν] [IsFiniteMeasure ν'] (hf : IsIntegrableActivation ν f)
    (hL : Integrable (fun θ => (L θ : ℝ) ^ 2) ν) (hfL : ∀ᵐ θ ∂ν, LipschitzWith (L θ) (f θ))
    (hconv : ∀ᵐ θ ∂ν, ConvexOn ℝ univ (f θ)) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    {C : ℝ≥0} (hξ : LipschitzOnWith C (fun r => ∫ θ, K θ r ∂ν') (Icc 0 1)) (c : ℝ) :
    ∃ p, IsMonotonePath 1 p ∧ ∀ q, IsMonotonePath 1 q →
      (((∫ θ, monotonePathRecursion (f θ) 1 q ∂ν +
          1 / 2 * (c - ∫ θ, (∫ s in (0 : ℝ)..1, K θ (q s)) ∂ν') : ℝ) : EReal) + isingEntropy q =
        isingParisiValue (fun k ζ q => ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν +
          1 / 2 * (c - ∫ θ, (∫ s in (0 : ℝ)..1, K θ (stepPath k ζ q s)) ∂ν')) ↔
      q =ᵐ[volume.restrict (Ioo 0 1)] p) := by
  have hg : LipschitzOnWith (1 / 2 * C) (fun r => 1 / 2 * (c - ∫ θ, K θ r ∂ν')) (Icc 0 1) :=
    .of_dist_le_mul fun r hr r' hr' => by
      have h := hξ.dist_le_mul r' hr' r hr
      rw [Real.dist_eq, dist_comm r'] at h
      rw [Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_left, abs_mul]
      simpa [mul_assoc] using h
  have e {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
      1 / 2 * (c - ∫ θ, (∫ s in (0 : ℝ)..1, K θ (p s)) ∂ν') =
        ∫ s in (0 : ℝ)..1, 1 / 2 * (c - ∫ θ, K θ (p s) ∂ν') := by
    have h := integral_mul_integral_overlapFunction_comm hu hB hK
      (integrable_const (μ := ν') (1 : ℝ)) hp
    simp only [one_mul] at h
    rw [h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (hp.intervalIntegrable_comp hξ.continuousOn)]
    simp
  obtain ⟨p, hp, h⟩ := hf.exists_forall_add_isingEntropy_eq_isingParisiValue_iff hL hfL hconv
    zero_le_one hg fun k ζ q hq hq1 => by rw [one_mul, ← e (hq.isMonotonePath hq1)]
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [← h q hq, one_mul, e hq]

end SpinGlasses
