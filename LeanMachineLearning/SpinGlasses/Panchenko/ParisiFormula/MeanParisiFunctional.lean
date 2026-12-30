/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp

/-!
# The mean Parisi functional for a random terminal function

Let `f θ` be terminal functions with one Lipschitz constant, where `θ` has the law `ν`. This file
shows that the Parisi functional `𝓟_{f θ}(μ)` is an integrable function of `θ`, and that its mean is
a continuous function of the order parameter `μ`. In a model with an external field, the terminal
functions are `f h x = log (2 cosh (x + h))`, and `ν` is the law of the field.

## Main results

* `SpinGlasses.exists_forall_abs_parisiFunctionalOfLaw_le`: a bound that is uniform in `μ` and in
  the terminal function, up to its value at `0`.
* `SpinGlasses.integrable_parisiFunctionalOfLaw_left`: the functional is integrable in `θ`.
* `SpinGlasses.continuous_integral_parisiFunctionalOfLaw`: the mean is continuous in `μ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f : Θ → ℝ → ℝ} {Cz Cy : ℝ → ℝ} {K : ℝ≥0}

/-- The value at a monotone path is at most `|g 0|` plus a constant that depends only on the
Lipschitz constant and on the total variance. -/
theorem exists_forall_abs_monotonePathRecursion_le (K : ℝ≥0) (T : ℝ) :
    ∃ B : ℝ, ∀ {g : ℝ → ℝ}, LipschitzWith K g → ∀ {p : ℝ → ℝ}, IsMonotonePath T p →
      |monotonePathRecursion g T p| ≤ |g 0| + B := by
  set u : ℝ → ℝ := fun y => K * |y| with hu
  have huL : LipschitzWith K u := .of_dist_le_mul fun x y => by
    simp only [hu, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) K.coe_nonneg
  have hi {g : ℝ → ℝ} (hg : LipschitzWith K g) : Integrable (fun y => g (√T * y))
      (gaussianReal 0 1) := by simpa using hg.integrable_comp_add_mul_gaussianReal 0 √T
  have he {g : ℝ → ℝ} (hg : LipschitzWith K g) : Integrable (fun y => Real.exp (g (√T * y)))
      (gaussianReal 0 1) := by
    simpa using hg.integrable_exp_mul_gaussianReal (m := 0) (v := 1) 1 0 √T
  refine ⟨|∫ y, u (√T * y) ∂gaussianReal 0 1| +
    |Real.log (∫ y, Real.exp (u (√T * y)) ∂gaussianReal 0 1)|, fun {g} hg {p} hp => ?_⟩
  have hgu (y : ℝ) : |g y - g 0| ≤ u y := by simpa [Real.dist_eq] using hg.dist_le_mul y 0
  obtain ⟨h1, h2⟩ := monotonePathRecursion_mem_Icc hg.continuous.measurable hg.isBigO_one_add_abs hp
  have h3 := integral_mono ((integrable_const (g 0)).sub (hi huL)) (hi hg)
    fun y => by have := (abs_le.1 (hgu (√T * y))).1; simp only [Pi.sub_apply]; linarith
  rw [integral_sub' (integrable_const _) (hi huL), integral_const, probReal_univ, one_smul] at h3
  have h4 := integral_mono (he hg) ((he huL).const_mul (Real.exp (g 0))) fun y => by
    dsimp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hgu (√T * y))).2])
  have h5 := Real.log_le_log (integral_exp_pos (he hg)) h4
  rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos (he huL)).ne',
    Real.log_exp] at h5
  have h6 := abs_le.1 (le_refl |g 0|)
  have h7 := le_abs_self (∫ y, u (√T * y) ∂gaussianReal 0 1)
  have h8 := le_abs_self (Real.log (∫ y, Real.exp (u (√T * y)) ∂gaussianReal 0 1))
  have h9 := abs_nonneg (∫ y, u (√T * y) ∂gaussianReal 0 1)
  have h10 := abs_nonneg (Real.log (∫ y, Real.exp (u (√T * y)) ∂gaussianReal 0 1))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A bound of the Parisi functional** that is uniform in the order parameter: it is at most
`|g 0| + B`, where `B` depends on `g` only through the Lipschitz constant. -/
theorem exists_forall_abs_parisiFunctionalOfLaw_le (K : ℝ≥0) (hzm : MonotoneOn Cz (Icc 0 1))
    (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1)) :
    ∃ B : ℝ, ∀ {g : ℝ → ℝ}, LipschitzWith K g → ∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      |parisiFunctionalOfLaw g Cz Cy μ| ≤ |g 0| + B := by
  obtain ⟨B, hB⟩ := exists_forall_abs_monotonePathRecursion_le K (Cz 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCy
  refine ⟨B + M, fun {g} hg μ => ?_⟩
  have h1 := hB hg ((isMonotonePath_quantile (μ : Measure (Icc (0 : ℝ) 1))).comp_monotoneOn hzm hz0)
  have h2 : |∫ x : Icc (0 : ℝ) 1, Cy x ∂(μ : Measure (Icc (0 : ℝ) 1))| ≤ M := by
    exact norm_integral_le_of_ae_norm_le (μ := (μ : Measure (Icc (0 : ℝ) 1)))
      (f := fun x : Icc (0 : ℝ) 1 => Cy x) (ae_of_all _ fun x => hM x x.property)
  have h3 := hM 1 (right_mem_Icc.2 zero_le_one)
  rw [Real.norm_eq_abs] at h3
  rw [parisiFunctionalOfLaw_def]
  rw [abs_le] at h1 h2 h3 ⊢
  exact ⟨by linarith [h1.1, h2.1, h3.2], by linarith [h1.2, h2.2, h3.1]⟩

variable [IsProbabilityMeasure ν] (hm : Measurable (Function.uncurry f))
  (h0 : Integrable (fun θ => f θ 0) ν)
include hm h0

/-- **The Parisi functional is an integrable function of the terminal function.** -/
theorem integrable_parisiFunctionalOfLaw_left (hf : ∀ θ, LipschitzWith K (f θ))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    Integrable (fun θ => parisiFunctionalOfLaw (f θ) Cz Cy μ) ν := by
  obtain ⟨B, hB⟩ := exists_forall_abs_parisiFunctionalOfLaw_le (Cy := Cy) K hzm hz0 hCy
  refine (h0.abs.add (integrable_const B)).mono' ?_ (ae_of_all _ fun θ => hB (hf θ) ⟨μ, ‹_›⟩)
  exact (aestronglyMeasurable_monotonePathRecursion_left hm
    (ae_of_all _ fun θ => (hf θ).isBigO_one_add_abs)
    ((isMonotonePath_quantile μ).comp_monotoneOn hzm hz0)).sub aestronglyMeasurable_const

/-- **The mean Parisi functional is continuous** in the order parameter. -/
theorem continuous_integral_parisiFunctionalOfLaw (hf : ∀ θ, LipschitzWith K (f θ))
    (hCz : ContinuousOn Cz (Icc 0 1)) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hCy : ContinuousOn Cy (Icc 0 1)) :
    Continuous fun μ : ProbabilityMeasure (Icc (0 : ℝ) 1) =>
      ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ ∂ν := by
  obtain ⟨B, hB⟩ := exists_forall_abs_parisiFunctionalOfLaw_le (Cy := Cy) K hzm hz0 hCy
  refine continuous_iff_seqContinuous.2 fun μ μ' hμ => ?_
  exact tendsto_integral_of_dominated_convergence (fun θ => |f θ 0| + B)
    (fun n => (integrable_parisiFunctionalOfLaw_left hm h0 hf hzm hz0 hCy _).aestronglyMeasurable)
    (h0.abs.add (integrable_const B)) (fun n => ae_of_all _ fun θ => hB (hf θ) _)
    (ae_of_all _ fun θ => ((continuous_parisiFunctionalOfLaw (hf θ).continuous.measurable
      (hf θ).isBigO_one_add_abs hCz hCy hzm hz0).tendsto μ').comp hμ)

end SpinGlasses
